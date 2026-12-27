/-
At a single marked observation time, the checkerboard transfer discount pays for two short bare intervals and their seams.
-/
import FH.DT_InsideProbe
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

def clean (τ : ℝ) (π : List Timed) (t : ℝ) :=
  ∀ a ∈ π, a.t ≠ t ∧ a.t ≠ t + Probe.span τ

def expense (τ cμ cp C d ε : ℝ) :=
  2*seam d ε + 2*envelope C d ε + trial τ cμ cp d ε

theorem one (ok : POk P τ cμ cp) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (b : Bare P (fun Y h => Φ Y h []) C) (hC : 0 ≤ C)
    (r : Base m d Q) (h : 768 ≤ d) (len : Q.len ≤ 768) (p : Wall Q π)
    (u : Q.t0 < t) (v : t+1 < Q.t1) (k : clean τ π t) :
    Bound (observed P Φ Q π {t}) (P.p*Q.vol + expense τ cμ cp C d P.ε₀) := by
  have hs : Interior Q t := ⟨u,by linarith⟩
  have m1 := short b hC ok.e0 (r.left hs) (by
    change t-Q.t0 ≤ _
    unfold Box.t1 at v
    linarith) (p.left hs)
  have n1 : (last Q hs).len ≤ 768 := by
    change Q.t1-t ≤ _
    unfold Box.t1
    linarith
  have n2 : (last Q hs).t0+Probe.span τ < (last Q hs).t1 := by
    rw [last_end]
    change t+_ < _
    have g : Probe.span τ ≤ 1/2 := ok.tau ▸ Probe.span_small P
    linarith
  have m2 := two ok hΦ b hC (r.right hs) h n1 (p.right hs) n2
    (fun a ha => (k _ (List.mem_filter.1 ha).1).2)
  have a := Temporal.compose hs hΦ p.region (fun q hq => (k _ hq).1)
    (by simp) (by simp [last,slab]) m1 m2
  rw [Finset.empty_union] at a
  refine a.mono (fun _ _ => le_rfl) ?_
  unfold expense
  linarith [cut_cost r (len.trans h) hs ok.e0,congrArg (P.p * ·) (volume_parts hs)]

def profitable (τ cμ cp C d ε : ℝ) : Prop :=
  expense τ cμ cp C d ε + 2*seam d ε + cap d ε ≤ -(gross τ/2)*d^2

structure Monitor (P : Params) (Φ : FHG.MPot) (m : ℕ) (d τ cμ cp C α : ℝ) : Prop where
  ok : POk P τ cμ cp
  pot : FHGR.U.PotOkM P.ε₀ Φ
  bare : Bare P (fun Y h => Φ Y h []) C
  coef : 0 ≤ C
  large : 768 ≤ d
  slope : 0 ≤ α
  rate : Cylinder P Φ m d α (cap d P.ε₀)
  profit : profitable τ cμ cp C d P.ε₀

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.one

