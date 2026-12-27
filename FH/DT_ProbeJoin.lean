/-
Temporal composition charges a single horizontal seam. A tested window pays for both bounding seams and one untested column.
-/
import FH.DT_ProbeWindow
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

def ticket (P : Params) (Φ : FHG.MPot) (α : ℝ) (Q : Box) (π : List Timed)
    (A : Finset ℝ) (x : ℝ) :=
  Bound (observed P Φ Q π A) (bill P α Q + x)

theorem weaken (h : ticket P Φ α Q π A x) (p : A ⊆ B₁) (e : x ≤ y) :
    ticket P Φ α Q π B₁ y :=
  Bound.mono h (subobserved p) (add_le_add_left e _)

namespace Monitor
variable (f : Monitor P Φ m d τ cμ cp C α)
include f

theorem profit_margin {a b : ℝ} (k : a ≤ b+1025) :
    2*seam d P.ε₀ + cap d P.ε₀ + expense τ cμ cp C d P.ε₀ + net τ*d^2*a ≤ net τ*d^2*b := by
  have u : 0 < gross τ := f.ok.tau ▸ gross_pos P
  have h := mul_le_mul_of_nonneg_left k (mul_nonneg u.le (sq_nonneg d))
  have j := f.profit
  unfold profitable at j
  unfold net
  linarith only [h,j]

theorem join {a b : ℝ} (r : Plate m d Q) (p : Wall Q π)
    (hs : Interior Q t) (mt : mark t)
    (v : ∀ u ∈ A, u ≤ t) (w : ∀ u ∈ B₁, t ≤ u)
    (l : ticket P Φ α (first Q hs) (before t π) A a)
    (h : ticket P Φ α (last Q hs) (after t π) B₁ b) :
    ticket P Φ α Q π (A ∪ B₁) (seam d P.ε₀ + a + b) := by
  have u := Temporal.compose hs f.pot p.region (avoids p mt) v w l h
  refine u.mono (fun _ _ => le_rfl) ?_
  linarith only [bill_parts hs P α,cut_cost r.toBase r.dur hs f.ok.e0]

theorem test (r : Plate m d Q) (p : Wall Q π) (k : clean τ π t)
    (len : Q.len ≤ 768) (u : Q.t0 < t) (v : t+1 < Q.t1) :
    ticket P Φ α Q π {t} (expense τ cμ cp C d P.ε₀) := by
  have b := one f.ok f.pot f.bare f.coef r.toBase f.large len p u v k
  exact b.mono (fun _ _ => le_rfl) (by unfold bill; linarith [mul_nonneg f.slope Q.hlen.le])

theorem whole (r : Plate m d Q) (p : Wall Q π) :
    ticket P Φ α Q π ∅ (cap d P.ε₀) := f.rate r p

end Monitor
end Inspect
end FH.DT
#print axioms FH.DT.Inspect.Monitor.join

