/-
Each probe with an aligned inner window earns a discount that covers up to 1025 original samples.
-/
import FH.DT_ProbeJoin
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Inspect
open Classical FH.F4 FH.BR Transfer Temporal Mirror
variable {m : ℕ} {Q B : Box} {P : Params} {Φ : FHG.MPot} {z : State}
variable {τ cμ cp C d e ε α t s x y : ℝ} {j : ℤ} {π : List Timed} {A B₁ : Finset ℝ}

namespace Monitor
variable (f : Monitor P Φ m d τ cμ cp C α)
include f

theorem step {a b : ℝ} (r : Plate m d Q) (p : Wall Q π) (k : clean τ π t)
    (hx : Interior Q x) (hy : Interior (last Q hx) y) (mx : mark x) (my : mark y)
    (len : y-x ≤ 768) (u : x < t) (v : t+1 < y)
    (s : ∀ w ∈ A, y ≤ w) (n : a ≤ b+1025)
    (tail : ticket P Φ α (last (last Q hx) hy) (after y (after x π)) A
      (cap d P.ε₀ - net τ*d^2*b)) :
    ticket P Φ α Q π ({t} ∪ A) (cap d P.ε₀ - net τ*d^2*a) := by
  have r' := upper r hx mx
  have p' := p.right hx
  have k' : clean τ (before y (after x π)) t :=
    fun q hq => k _ (List.mem_filter.1 (List.mem_filter.1 hq).1).1
  have mid := f.test (lower r' hy my) (p'.left hy) k' len u (by rw [first_end]; exact v)
  have rt := f.join r' p' hy my (by simp; linarith) s mid tail
  have m : ∀ w ∈ ({t} ∪ A : Finset ℝ), x ≤ w := by
    intro w hw
    rcases Finset.mem_union.1 hw with h|h
    · exact u.le.trans_eq (Finset.mem_singleton.1 h).symm
    · exact le_trans (by linarith : x ≤ y) (s w h)
  have h := f.join r p hx mx (by simp) m
    (f.whole (lower r hx mx) (p.left hx)) rt
  rw [Finset.empty_union] at h
  exact weaken h (Finset.Subset.refl _) (by linarith only [f.profit_margin n])

end Monitor
end Inspect
end FH.DT
#print axioms FH.DT.Inspect.Monitor.step

