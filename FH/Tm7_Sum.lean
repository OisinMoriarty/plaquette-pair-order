/-
FH.Tm7_Sum. Sum over all free labels, lengths and times. Only the finite and time-independent upper estimate is required to be measurable.
-/
import FH.Tm7_Reflect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
def bare (P : Params) (g : ℝ) (Q : Box) (lam : Record) :=
  FHG.kernelF P g 0 0 Q lam.wlo lam.whi lam.timed (fun _ => 1)

def actual (P : Params) (g : ℝ) (y : FHG.Fld) (Ψ : History → ℝ) (Q : Box) (lam : Record) :=
  FHG.kernelF P g y.vec Ψ Q lam.wlo lam.whi lam.timed (FHG.skewF y)

def net (g : ℝ) (Q : Box) (lam : Record) := er g ^ (netCount Q lam).natAbs

theorem sum (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6) (hw : WellFormed Q lam)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4) (a : ∀ x, -C ≤ Ψ x) (t : ℝ) :
    E t * bare P g Q lam + E t * bare P g Q lam ≤
    E C * actual P g y Ψ Q lam +
      (E (t+t) * net g Q lam) * E (limit (boosted P) 49 Q) := by
  obtain ⟨hb,hs⟩ := fields hy
  have f : E (t+t) * net g Q lam ≠ ⊤ :=
    ENNReal.mul_ne_top (E_ne _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left' (major_le (opp hb) Q (boosted P) 49) _))
  simp only [bare,actual,FHG.kernelF,mul_one,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ (E_ne t),← lintegral_const_mul' _ _ (E_ne C),
    ← lintegral_const_mul' _ _ f, ← lintegral_add_right _ (measurable_const
    (a := E (t+t) * net g Q lam * major (boosted P) 49 Q (-y.vec) ev))]
  refine le_trans (le_lintegral_add _ _) (lintegral_mono fun ts =>
    (reflect P g y.vec Q lam.wlo lam.whi lam.timed ts ev t).trans ?_)
  rw [mul_assoc (E (t+t)) (net g Q lam)]
  exact add_le_add (plus hs a P g Q lam.wlo lam.whi lam.timed ts ev)
    (mul_le_mul_left' (reverse_bound p d hw hg hg1 (opp hb) ts ev) _)

#print axioms sum
end FH.Tm7
