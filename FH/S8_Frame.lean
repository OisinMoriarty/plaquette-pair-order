/-
FH.S8_Frame. The two actual time cuts and the four spatial strips.
-/
import FH.S8_Thin
noncomputable section
namespace FH.S8
open FH
variable {Q W : Box} {s b : ℝ}

theorem Inset.frame (h : Inset Q W s b) :
    ∃ V D U, Frame Q V D U W (strip Q W) s b := by
  have pl := h.lo
  have pr := h.hi
  have mt := ordered W
  have oq : Q.t1 = Q.t0 + Q.len := rfl
  let V := {Q with len := W.t1-Q.t0, hlen := by linarith}
  let D := {Q with len := W.t0-Q.t0, hlen := by linarith}
  let U := {Q with t0 := W.t1, len := Q.t1-W.t1, hlen := by linarith}
  have v : V.t1 = W.t1 := by change Q.t0 + (W.t1-Q.t0) = _;ring
  have d : D.t1 = W.t0 := by change Q.t0 + (W.t0-Q.t0) = _;ring
  have u : U.t1 = Q.t1 := by change W.t1 + (Q.t1-W.t1) = _;ring
  have out : Rows Q V (fun _ : Unit => U) := rows_single rfl rfl rfl v.symm u
  have mid : Rows V D (pair W (strip Q W)) := by
    refine ⟨⟨h.sites.sub,h.sites.cov,h.sites.dis⟩,rfl,rfl,by rw [d,v];exact mt,?_⟩
    rintro (_|i)
    · exact ⟨d.symm,v.symm⟩
    · obtain ⟨i0,il⟩ := strip_time Q W i
      exact ⟨i0.trans d.symm, by rw [pair,v,Box.t1,i0,il];rfl⟩
  have szv : Sized s V := ⟨by change 1 ≤ W.t1-Q.t0;linarith,
    by change W.t1-Q.t0 ≤ 2*s;linarith [h.dur],h.x.wide,h.y.wide⟩
  have szd : Sized s D := ⟨by change 1 ≤ W.t0-Q.t0;linarith,
    by change W.t0-Q.t0 ≤ 2*s;linarith [h.dur],h.x.wide,h.y.wide⟩
  have szu : Sized s U := ⟨by change 1 ≤ Q.t1-W.t1;linarith,
    by change Q.t1-W.t1 ≤ 2*s;linarith [h.dur],h.x.wide,h.y.wide⟩
  exact ⟨V,D,U,out,mid,szd.thin h.x.whole h.y.whole (Or.inr (Or.inr h.left)),
    szu.thin h.x.whole h.y.whole (Or.inr (Or.inr h.right)),fun i => (h.szb i).2,
    szv,szd,szu,h.szw,fun i => (h.szb i).1⟩

#print axioms Inset.frame
end FH.S8
