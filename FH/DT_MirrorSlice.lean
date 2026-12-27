/-
Cutting a column of height at most twice the side costs at most one horizontal seam and one aligned cube.
-/
import FH.DT_MirrorCubic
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


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}

open Partition
variable {m : ℕ} {z : State} {str q e A C d : ℝ}


theorem volume_parts (hs : Interior Q t) :
    (first Q hs).vol + (last Q hs).vol = Q.vol := by
  simp only [first,last,Box.vol,slab,Box.t1]
  ring

theorem Base.left (r : Base m d Q) (hs : Interior Q t) : Base m d (first Q hs) :=
  ⟨r.grid,r.xy,r.width,r.side,r.large,r.small,r.cells,r.corner⟩

theorem Base.right (r : Base m d Q) (hs : Interior Q t) : Base m d (last Q hs) :=
  ⟨r.grid,r.xy,r.width,r.side,r.large,r.small,r.cells,r.corner⟩

variable {α : ℝ}

theorem cut_long (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (h₀ : 0 ≤ P.ε₀)
    (hb : ExactCube P Φ m d (α*d)) (a : Cylinder P Φ m d α C)
    (r : Base m d Q) (l : mark Q.t0) (u : mark Q.t1) (dur : Q.len ≤ 2*d) (p : Wall Q π) :
    Bound (observed P Φ Q π ∅) (P.p*Q.vol + α*Q.len + (C+240*d^2*P.ε₀)) := by
  by_cases h : Q.len ≤ d
  · exact (a ⟨r,l,u,h⟩ p).mono (fun _ _ => le_rfl) (by linarith [mul_nonneg (sq_nonneg d) h₀])
  have hs : Interior Q (Q.t0+d) :=
    ⟨by linarith [r.large],by unfold Box.t1; linarith⟩
  have mt := l.add r.marked
  have g : (first Q hs).len = d := by simp [first,slab]
  have h1 : Plate m d (first Q hs) := ⟨r.left hs,l,by rw [first_end]; exact mt,g.le⟩
  have h2 : Plate m d (last Q hs) :=
    ⟨r.right hs,mt,by rw [last_end]; exact u,by change Q.t1-(Q.t0+d) ≤ d; unfold Box.t1; linarith⟩
  obtain ⟨j,hj⟩ := mt.whole
  have q : ∀ x ∈ π, x.t ≠ Q.t0+d := fun x hx e => p.nint x hx j (e.trans hj.symm)
  have v := Temporal.compose hs hΦ p.region q (by simp) (by simp)
    (hb h1 g (p.left hs)) (a h2 (p.right hs))
  rw [Finset.union_empty] at v
  refine v.mono (fun _ _ => le_rfl) ?_
  have t : (last Q hs).len = Q.len-d := by simp [last,slab,Box.t1]
  rw [t]
  linarith [r.seam dur hs h₀,congrArg (P.p * ·) (volume_parts hs)]

theorem reflected (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (h₀ : 0 ≤ P.ε₀)
    (ch : Chron (fun Y h => Φ Y h [])) (hb : ExactCube P Φ m d (α*d))
    (a : Cylinder P Φ m d α C) (g : C + 480*d^2*P.ε₀ ≤ 2*s) :
    Cylinder P Φ m d α s := by
  intro B l r p
  obtain ⟨j,u⟩ := (r.lo.add r.lo).whole
  rw [← two_mul] at u
  have t : (twice B).len ≤ 2*d := by change 2*B.len ≤ _; linarith [r.dur]
  have h := cut_long hΦ h₀ hb a r.toBase.twice r.dblLo r.dblHi t (p.reflect j u)
  refine half hΦ ch p.toSide u h ?_
  rw [twice_vol]
  rw [show (twice B).len = 2*B.len from rfl]
  linarith [r.toBase.twice.seam t (mid B) h₀]

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.reflected

