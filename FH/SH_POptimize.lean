/-
  Optimize the mesh under the tilt threshold, paying the surface term either at the width cap or from the quadratic field cost.
-/
import FH.SH_PLeaves
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}

theorem twice {u v σ : ℝ} (hu : 0 < u) (uv : u ≤ v) (vu : v ≤ 2*u) (hs : 0 ≤ σ) :
    u^σ/u ≤ 2 * (v^σ/v) := by
  have pv := hu.trans_le uv
  rw [← mul_div_assoc,div_le_div_iff₀ hu pv]
  have h := mul_le_mul (Real.rpow_le_rpow hu.le uv hs) vu pv.le (by positivity)
  exact h.trans_eq (by ring)

theorem chose_level (X : FHG.Fix3) (b : Fin 3 → ℝ) (hX : X.Ok) (hw : (mesh 0:ℝ) ≤ w) :
    ∃ j, (mesh j:ℝ) ≤ w ∧ level X b (mesh j) ∧
      (mesh j:ℝ)^X.σ/(mesh j:ℝ) ≤ 2 * (FHG.n3 b^2 + w^X.σ/w) := by
  obtain ⟨j,_,hu,ho,z⟩ := select_mesh (j₀:=0) (w:=4*w) (level X b) (by linarith) (Or.inl rfl)
  have p := mesh_one j
  have q : 0 < (mesh j:ℝ) := by linarith
  have qw : 0 < w := by linarith
  have hs : 0 ≤ X.σ := hX.x.g11.1.le
  refine ⟨j,by linarith,ho,?_⟩
  rcases z with z|z
  · exact (twice q (by linarith : (mesh j:ℝ) ≤ w) (by linarith) hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) zero_le_two)
  · have z' : ¬ FHG.n3 b ≤ (2 * (mesh j:ℝ)) ^ (-(X.X.P₀.γ + X.X.P₀.δ)) :=
      fun h => z (.inr h)
    let v := 2 * (mesh j:ℝ)
    have hv : 1 ≤ v := by unfold v; linarith
    have hv' := zero_lt_one.trans_le hv
    have aux : v^X.σ/v ≤ FHG.n3 b ^ 2 := by
      rw [← wt hv']
      refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hv'.le _) (lt_of_not_ge z').le 2)
      rw [sq,← Real.rpow_add hv']
      refine Real.rpow_le_rpow_of_exponent_le hv ?_
      unfold FHG.Fix3.σ; linarith [hX.x.g9]
    have h := twice q (show (mesh j:ℝ) ≤ v by unfold v;linarith) le_rfl hs
    exact h.trans (mul_le_mul_of_nonneg_left
      (aux.trans (le_add_of_nonneg_right (by positivity))) zero_le_two)

def quad (X : FHG.Fix3) (Cb C₀ K : ℝ) := max Cb X.X.C₁ + 2 * rateC X C₀ K
def trim (X : FHG.Fix3) (C₀ K : ℝ) := 2 * rateC X C₀ K

theorem Setup.constant (h : Setup rk X Cs ps c Cb C₀ K w) (hw : (mesh 0:ℝ) ≤ w)
    (hs : w ≤ s) (hq : Large Q w) (hb : n3 b ≤ 1) (G : Graph) :
    Bound rk c G (fixed c.P G b) Q s
      (dens (main c.P (quad X Cb C₀ K) b) (trim X C₀ K) X.σ w * Q.vol) := by
  obtain ⟨j,hj,ht,hf⟩ := chose_level X b h.ok hw
  have v : Large Q (mesh j) := ⟨hj.trans hq.1,hj.trans hq.2.1,hj.trans hq.2.2⟩
  refine (h.at_level hb (le_max_left Cb X.X.C₁) (le_max_right Cb X.X.C₁) hj ht G v
    (hj.trans hs)).mono (mul_le_mul_of_nonneg_right ?_ (volume_nn Q))
  unfold dens main quad trim
  linarith only [mul_le_mul_of_nonneg_left hf (rateC_nn h.ok h.c0 h.k1)]

#print axioms Setup.constant
end FH.QG.SH.MF
