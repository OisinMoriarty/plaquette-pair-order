/-
  On widths below the pressure range there can be no retained flag. The pin cost and potential errors fit the surface allowance.
-/
import FH.SH_PSetup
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

theorem bare_numeric {P : Params} {g : ℝ} (hC : 0 < C₀) (hK : 1 ≤ K) (hX : X.Ok)
    (hB : Cb ≤ B) (h : w * (P.ε₀ + g) ≤ 256 + K) (hu : 1 ≤ w) (hq : Large Q w)
    (b : Fin 3 → ℝ) : FH.F4.bE P Cb C₀ g b Q ≤
      dens (main P B b) (FH.F8.budget X C₀ K) X.σ w * Q.vol := by
  have p : 0 < w := by linarith
  have v := volume_nn Q
  have hs : 0 ≤ X.σ := hX.x.g11.1.le
  have c := FH.F8.budget_pos hC hK X
  have hm := pay (b:=b) p hC.le hB h
  have le : C₀*(256+K) + 2*C₀ ≤ FH.F8.budget X C₀ K := by
    unfold FH.F8.budget
    linarith [abs_nonneg X.X.C₂]
  have f : C₀*(256+K)/w + C₀*(2/w) ≤ FH.F8.budget X C₀ K * (w^X.σ/w) := by
    calc
      _ = (C₀*(256+K) + 2*C₀)/w := by ring
      _ ≤ FH.F8.budget X C₀ K/w := div_le_div_of_nonneg_right le p.le
      _ ≤ FH.F8.budget X C₀ K * (w^X.σ/w) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right c.le (Real.one_le_rpow hu hs)) p.le
  unfold FH.F4.bE dens main
  rw [show FH.n3 b = FHG.n3 b from rfl]
  linarith only [mul_le_mul_of_nonneg_right hm v,mul_le_mul_of_nonneg_left (lateral p hq) hC.le,
    mul_le_mul_of_nonneg_right f v]

theorem Setup.bare_leaf (h : Setup rk X Cs ps c Cb C₀ K w) (hs : s < 3/2*c.Df)
    (hl : s ≤ w) (hu : 1 ≤ s) (hq : Large Q s) (hb : n3 b ≤ 1)
    (hB : Cb ≤ B) (G : Graph) :
    Bound rk c G (fixed c.P G b) Q s
      (dens (main c.P B b) (FH.F8.budget X C₀ K) X.σ s * Q.vol) := by
  intro hg Fl hf lam E hw _
  have hn := small_flags hf h.paper.hk (zero_le_one.trans hu) (hs.trans (bare_limit h.prior))
  subst Fl
  have hε : s*c.P.ε₀ ≤ 256 := by
    obtain ⟨_,_,_,he,_,hd⟩ := h.prior.par
    linarith only [hd,mul_le_mul_of_nonneg_right hs.le he]
  have ht : s*(c.P.ε₀+c.g) ≤ 256+K := by
    rw [mul_add]
    exact add_le_add hε ((mul_le_mul_of_nonneg_right hl (g_nonneg c)).trans h.pins)
  exact (h.bare G b hb Q (hu.trans hq.2.2) lam E hw hg.edge).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (bare_numeric h.c0 h.k1 h.ok hB ht hu hq b)))

#print axioms Setup.bare_leaf
end FH.QG.SH.MF
