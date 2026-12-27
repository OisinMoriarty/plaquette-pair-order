/-
The top mesh. Stop when the next scale would exceed a quarter of the
width or break the slope test. In the second case the grading error
can be absorbed into |b|² with coefficient 1, uniformly in the exponents.
-/
import FH.F8_Price
import FH.F8_Grade
import FH.GR_10
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG (Fix3)
theorem mesh_gt (x : ℝ) : ∃ i : ℕ, x < (mesh i:ℝ) := by
  obtain ⟨i,hi⟩ := exists_nat_gt x
  refine ⟨i, hi.trans_le ?_⟩
  have u : i ≤ 2^i := (Nat.lt_two_pow_self).le
  exact_mod_cast u.trans (Nat.le_mul_of_pos_right (2^i) (by decide : 0 < b₀))

theorem select_mesh {j₀ : ℕ} {w : ℝ} (ok : ℝ → Prop)
    (hw : 4 * (mesh j₀:ℝ) ≤ w) (ho : ok (mesh j₀)) :
    ∃ j : ℕ, j₀ ≤ j ∧ 4 * (mesh j:ℝ) ≤ w ∧ ok (mesh j) ∧
      (w ≤ 8 * (mesh j:ℝ) ∨ ¬ok (2 * (mesh j:ℝ))) := by
  classical
  by_contra! hn
  have g : ∀ j, j₀ ≤ j → 4 * (mesh j:ℝ) ≤ w ∧ ok (mesh j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hw,ho⟩
    | succ j hj ih =>
      obtain ⟨a,z⟩ := hn j hj ih.1 ih.2
      rw [mesh_succ];push_cast
      exact ⟨by linarith,z⟩
  obtain ⟨i,hi⟩ := mesh_gt w
  have le : (mesh i:ℝ) ≤ mesh (max i j₀) := by exact_mod_cast mesh_mono (le_max_left i j₀)
  linarith [mesh_one i,(g _ (le_max_right i j₀)).1]

theorem wt {σ w : ℝ} (p : 0 < w) : w ^ (-1 + σ) = w^σ/w := by
  rw [add_comm,Real.rpow_add p,Real.rpow_neg_one, div_eq_mul_inv]

theorem grow {σ w u C E : ℝ} (s : 0 < σ) (p : 0 < u) (uw : u ≤ w)
    (wu : w ≤ 8*u) (c : 0 ≤ C) (e : 8*C ≤ E) :
    C * (u^σ/u) ≤ E * w^(-1+σ) := by
  have q := p.trans_le uw
  rw [wt q]
  calc
    _ ≤ C * (w^σ/u) := by gcongr
    _ = (w/u*C) * (w^σ/w) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mpr wu) c).trans e) (by positivity)

/-- A fixed initial level suffices, regardless of how small the exponent gap is. -/
theorem start_level {F : Fix3} (h : F.Ok) (C : ℝ) :
    ∃ i : ℕ, ∀ j : ℕ, i ≤ j → ∀ b : Fin 3 → ℝ,
      ¬ FHG.n3 b ≤ (2 * (mesh j:ℝ)) ^ (-(F.X.P₀.γ+F.X.P₀.δ)) →
      C * ((mesh j:ℝ)^F.σ/(mesh j:ℝ)) ≤ FHG.n3 b^2 := by
  set a := -(F.X.P₀.γ+F.X.P₀.δ)
  have gap : -1 + F.σ < a+a := by unfold FHG.Fix3.σ;linarith [h.x.g9]
  obtain ⟨x,hx⟩ := eventually_atTop.mp (FHGR.small_pow gap C (show 0 < (2:ℝ)^(a+a) by positivity))
  obtain ⟨i,hi⟩ := mesh_gt x
  refine ⟨i,fun j ij b hb => ?_⟩
  have p : 0 < (mesh j:ℝ) := by linarith [mesh_one j]
  have l : x ≤ (mesh j:ℝ) := hi.le.trans (by exact_mod_cast mesh_mono ij)
  have g := hx _ l
  have pp := mul_pos (by norm_num : (0:ℝ) < 2) p
  rw [wt p,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) p.le, Real.rpow_add pp, ←pow_two] at g
  exact g.trans (pow_le_pow_left₀ (Real.rpow_nonneg pp.le a) (lt_of_not_ge hb).le 2)
end FH.F8
#print axioms FH.F8.start_level
#print axioms FH.F8.select_mesh
