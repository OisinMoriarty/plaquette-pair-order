/-
A probe surrounded by two short unobserved intervals. Its fixed positive duration depends only on the hopping rate.
-/
import FH.DT_ThinColumns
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

def gross (τ : ℝ) := τ/8 * Probe.span τ
def seam (d ε : ℝ) := 60*d^2*ε
def cap (d ε : ℝ) := 480*d^2*ε + 1
def envelope (C d ε : ℝ) := C * (768*d^2*ε + 1536*d)
def trial (τ cμ cp d ε : ℝ) :=
  -(discount τ cμ cp ε)*(d^2 * Probe.span τ) + Probe.speed τ * (4*d)* Probe.span τ + 4

theorem gross_pos (P : Params) : 0 < gross P.τ := mul_pos (by linarith [P.hτ] : 0 < P.τ/8)
  (Probe.span_pos P)

theorem cut_cost (r : Base m d Q) (len : Q.len ≤ d) (hs : Interior Q t) (he : 0 ≤ ε) :
    Temporal.cost hs ε ≤ seam d ε :=
  cost_le hs he r.large r.width.le r.w2.le len

theorem short (b : Bare P (fun Y h => Φ Y h []) C) (hC : 0 ≤ C)
    (he : 0 ≤ P.ε₀) (r : Base m d Q) (len : Q.len ≤ 768) (p : Wall Q π) :
    Bound (observed P Φ Q π ∅) (P.p*Q.vol + envelope C d P.ε₀) := by
  rw [vacant]
  refine (b Q π p.fits).mono (fun _ _ => le_rfl) ?_
  rw [r.vol,r.width,r.w2]
  unfold envelope
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hC) _
  have h := r.large
  linarith [mul_le_mul_of_nonneg_left len (mul_nonneg he (sq_nonneg d)),
    mul_le_mul_of_nonneg_left len (by linarith : 0 ≤ d)]

theorem middle (ok : POk P τ cμ cp) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (r : Base m d Q) (len : Q.len = Probe.span τ) (p : Wall Q π) :
    Bound (observed P Φ Q π {Q.t0}) (P.p*Q.vol + trial τ cμ cp d P.ε₀) := by
  refine (Temporal.at_start ok hΦ p.toSide len.le).mono (fun _ _ => le_rfl) ?_
  rw [r.vol,r.width,r.w2,len]
  unfold trial
  exact le_of_eq (by ring)

theorem two (ok : POk P τ cμ cp) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (b : Bare P (fun Y h => Φ Y h []) C) (hC : 0 ≤ C)
    (r : Base m d Q) (h : 768 ≤ d) (len : Q.len ≤ 768) (p : Wall Q π)
    (u : Q.t0+Probe.span τ < Q.t1) (k : ∀ a ∈ π, a.t ≠ Q.t0+Probe.span τ) :
    Bound (observed P Φ Q π {Q.t0})
      (P.p*Q.vol + (seam d P.ε₀ + trial τ cμ cp d P.ε₀ + envelope C d P.ε₀)) := by
  have hs : Interior Q (Q.t0+Probe.span τ) :=
    ⟨lt_add_of_pos_right _ (ok.tau ▸ Probe.span_pos P),u⟩
  have m1 := middle ok hΦ (r.left hs) (by simp [first,slab]) (p.left hs)
  have m2 := short b hC ok.e0 (r.right hs) (by
    change Q.t1 - _ ≤ _
    unfold Box.t1
    linarith [hs.1]) (p.right hs)
  have v := Temporal.compose hs hΦ p.region k
    (by simp [first,slab]; linarith [hs.1]) (by simp) m1 m2
  rw [Finset.union_empty] at v
  refine v.mono (fun _ _ => le_rfl) ?_
  linarith [cut_cost r (len.trans h) hs ok.e0,congrArg (P.p * ·) (volume_parts hs)]

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.two

