/-
Aligned windows at a probe, and monotonicity of the observed transfer relative to the tested times.
-/
import FH.DT_ProbeThreshold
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

theorem interval (t : ℝ) : ∃ x y : ℝ, mark x ∧ mark y ∧
    t-512 ≤ x ∧ x < t ∧ t+1 < y ∧ y ≤ t+512 ∧ y-x ≤ 768 := by
  let j := ⌊t/256⌋
  have u : (j:ℝ) ≤ t/256 := Int.floor_le _
  have v : t/256 < (j:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨256*((j:ℝ)-1),256*((j:ℝ)+2),⟨j-1,?_⟩,⟨j+2,?_⟩,?_⟩
  · norm_num [b₀]
  · norm_num [b₀]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem subobserved (h : A ⊆ B₁) (w v : XR Q.sites) :
    observed P Φ Q π B₁ w v ≤ observed P Φ Q π A w v := by
  refine lists_le 0 ?_
  intro L hl _ _
  rw [sample_list hl,sample_list hl]
  unfold kept
  split
  · rename_i k
    split
    · exact le_rfl
    · rename_i v
      exact False.elim (v (fun t ht => k t (h ht)))
  exact bot_le

theorem duration_left (hs : Interior Q t) : (first Q hs).len ≤ Q.len := by
  have k := hs.2
  change t-Q.t0 ≤ _
  unfold Box.t1 at k
  linarith

theorem duration_right (hs : Interior Q t) : (last Q hs).len ≤ Q.len := by
  change Q.t1-t ≤ _
  unfold Box.t1
  linarith [hs.1]

theorem durations (hs : Interior Q t) : (first Q hs).len + (last Q hs).len = Q.len := by
  simp only [first,last,Box.t1,slab]
  ring

theorem lower (r : Plate m d Q) (hs : Interior Q t) (mt : mark t) : Plate m d (first Q hs) :=
  ⟨r.toBase.left hs,r.lo,by rw [first_end]; exact mt,(duration_left hs).trans r.dur⟩

theorem upper (r : Plate m d Q) (hs : Interior Q t) (mt : mark t) : Plate m d (last Q hs) :=
  ⟨r.toBase.right hs,mt,by rw [last_end]; exact r.hi,(duration_right hs).trans r.dur⟩

theorem avoids (p : Wall Q π) (mt : mark t) : ∀ a ∈ π, a.t ≠ t := by
  obtain ⟨j,rfl⟩ := mt.whole
  exact fun a ha => p.nint a ha j

def bill (P : Params) (α : ℝ) (Q : Box) := P.p*Q.vol + α*Q.len
def net (τ : ℝ) := gross τ / 2050

theorem bill_parts (hs : Interior Q t) (P : Params) (α : ℝ) :
    bill P α (first Q hs) + bill P α (last Q hs) = bill P α Q := by
  unfold bill
  linarith [congrArg (P.p * ·) (volume_parts hs),congrArg (α * ·) (durations hs)]

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.interval
#print axioms FH.DT.Inspect.subobserved

