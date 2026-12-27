/-
FH.N8_Price. Use the lower endpoint of the allowed price interval
at the parent scale. This choice is uniform in the limiting price ratio.
-/
import FH.N8_Cost
import FH.N8_Relief
import FH.F8_Price
import FH.T_F19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.T
local notation "er" => ENNReal.ofReal
variable {F : FHG.Fix3} {c : Case} {x : Fin 3 → ℝ}

theorem low_price (hF : F.Ok) (hs : SameP F.X.P₀ c.P)
    (hr : Range c) (hw : B9 c.P c.D c.H c.Hact) (h1 : 1 ≤ c.D) :
    ∃ H h, FH.F8.Price F c.D H h ∧ h ≤ c.Hact ∧ h ≠ ⊤ ∧ h.toReal ≤ c.D ^ c.P.ξ₁ := by
  let s := c.D ^ c.P.ξ₁
  let H := er (cstar c.P * s)
  let f := er (1 - c.D ^ (-c.P.δ))
  have d : 0 < c.D := by linarith
  have f1 : f ≤ 1 := ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
  have m : f * H ≤ H := (mul_le_mul_right' f1 H).trans_eq (one_mul H)
  have fin : H ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨H, f * H, ⟨?_, ?_⟩, (mul_le_mul_left' hr f).trans hw.1, ne_top_of_le_ne_top fin m, ?_⟩
  · change er (cstar F.X.P₀ * c.D ^ F.X.P₀.ξ₁) ≤ er (cstar c.P * c.D ^ c.P.ξ₁)
    rw [same_cstar hs, same_ξ hs]
  · refine ⟨?_, m⟩
    unfold f
    rw [same_δ hs]
  · have p : 0 < c.P.ξ₁ := by rw [same_ξ hs]; exact (FHGR.exps hF).2.2.1
    have cc : cstar c.P ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (c.P.K : ℝ)]) (by linarith)
    apply (ENNReal.toReal_mono fin m).trans
    rw [show H = er (cstar c.P * s) from rfl, ENNReal.toReal_ofReal
      (mul_nonneg (cstar_pos _).le (Real.rpow_nonneg d.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg d.le _) cc

lemma rev_norm {u : ℝ} (hu : 0 < u) (x : Fin 3 → ℝ) :
    FHG.n3 (rev u x) = u * n3 x := by
  unfold FHG.n3 n3 rev
  simp only [neg_sq, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]

lemma boosted (h1 : 1 ≤ c.D) (hd : 0 < c.P.δ) (t : B10 c.P c.D c.H x) :
    FHG.n3 (rev (c.D ^ (c.P.δ/2)) x) ≤ c.a := by
  have d : 0 < c.D := by linarith
  have a := amp_pos c.P c.H d
  rw [rev_norm (by positivity)]
  refine (mul_le_mul_of_nonneg_left (t.trans (min_le_right _ _)) (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add d]
  exact mul_le_of_le_one_left a.le (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))

#print axioms low_price
#print axioms boosted
end FH.N8
