/-
FH.S8_Empty. No action of the original record enters the inset.
-/
import FH.S8_Frame
noncomputable section
namespace FH.S8
open FH FH.HX.Cu
variable {Q W : Box} {s b : ℝ} {a : Action} {lam : Record}

theorem Inset.deep (h : Inset Q W s b) (ha : inB W a) (f : Face) :
    8 < faceDepth Q f a.u.x a.t := by
  obtain ⟨x,t0,t1⟩ := ha
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at x
  have x0 := h.x.lo
  have x1 := h.x.hi
  have y0 := h.y.lo
  have y1 := h.y.hi
  cases f
  · simp only [faceDepth];exact_mod_cast (show 8 < a.u.x.1 - Q.x1 by omega)
  · simp only [faceDepth];exact_mod_cast (show 8 < Q.x1 + (Q.L1:ℤ) - 1 - a.u.x.1 by omega)
  · simp only [faceDepth];exact_mod_cast (show 8 < a.u.x.2 - Q.x2 by omega)
  · simp only [faceDepth];exact_mod_cast (show 8 < Q.x2 + (Q.L2:ℤ) - 1 - a.u.x.2 by omega)
  · simp only [faceDepth]; linarith [h.lo]
  · simp only [faceDepth]; linarith [h.hi]

theorem close (h : WellFormed Q lam) (hd : lam.added = []) (hc : CapsNear Q lam)
    (ha : a ∈ lam.acts) : faceDepth Q a.f a.u.x a.t ≤ 8 := by
  have na : a.kind ≠ .added := by
    intro e
    have m : a ∈ lam.added := List.mem_filter.mpr ⟨ha,by simp [e]⟩
    rw [hd] at m;contradiction
  rcases (show a.kind = .cap ∨ a.kind = .half by cases e : a.kind <;> simp_all) with cap|half
  · exact hc _ ha cap
  obtain ⟨-, -, -, hf, hw⟩ := h _ ha
  have t := (hf half).1
  have w := hw na
  cases e : a.f <;> simp only [e,Face.temporal] at t w <;> try contradiction
  all_goals
    simp only [faceDepth,(w.2 half)]
    push_cast
    linarith

theorem Inset.empty (h : Inset Q W s b) (hw : WellFormed Q lam) (hd : lam.added = [])
    (hc : CapsNear Q lam) (V : Box) : clip W (clip V lam.acts) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨m,p⟩ := (mem_clip _ _ _).mp ha
  exact not_le_of_gt (h.deep p a.f) (close hw hd hc ((clip_sub _ _).subset m))

#print axioms Inset.empty
end FH.S8
