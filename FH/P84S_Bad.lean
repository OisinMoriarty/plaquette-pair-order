/-
Initial and final clock cuts exchange under a time turn. At a tie in
the finite list the threshold can be moved just beyond the tie.
-/
import FH.P84S_Numbers
open scoped ENNReal
noncomputable section
namespace FH.P84S

def Excess (l : List Action) (b : ℝ) : Prop := ∃ θ : ℝ,
  |(sumDn (l.filter fun a => decide (a.t < θ)) : ℝ)| > b ∨
  |(sumDn (l.filter fun a => decide (θ ≤ a.t)) : ℝ)| > b

def wallWord (r : Record) (f : Face) := if f = .tlo then r.wlo else r.whi

namespace Motion
variable {m : Motion} {l l' : List Action} {b : ℝ}

theorem seg_abs (h : l'.Perm (l.map m.action)) {p p' : ℝ → Bool}
    (e : ∀ a ∈ l, p' (m.t.real a.t) = p a.t) :
    |(sumDn (l'.filter fun a => p' a.t) : ℝ)| = |(sumDn (l.filter fun a => p a.t) : ℝ)| := by
  have hh : (l'.filter fun a => p' a.t).Perm ((l.filter fun a => p a.t).map m.action) := by
    refine (h.filter _).trans ?_
    rw [List.filter_map]
    exact List.Perm.of_eq (congrArg (List.map m.action) (List.filter_congr e))
  rw [m.increment hh]
  cases et : m.t.rev <;> simp [sign,et]

theorem excess_of (h : l'.Perm (l.map m.action)) (he : Excess l' b) : Excess l b := by
  obtain ⟨θ,hθ⟩ := he
  cases et : m.t with
  | keep =>
    refine ⟨θ,?_⟩
    rw [seg_abs h (p:=fun t => decide (t < θ)) (p':=fun t => decide (t < θ))
      (fun a _ => by rw [et]; rfl),
      seg_abs h (p:=fun t => decide (θ ≤ t)) (p':=fun t => decide (θ ≤ t))
      (fun a _ => by rw [et]; rfl)] at hθ
    exact hθ
  | turn c =>
    obtain ⟨θ',_,hh⟩ := R7.cut_ex (c-θ) (l.map R7.pr)
    have hs (a : Action) (ha : a ∈ l) : m.t.real a.t < θ ↔ θ' ≤ a.t := by
      have e : c - θ < a.t ↔ θ' ≤ a.t := hh _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      rw [← e,et,Sign.real]; constructor <;> intro <;> linarith
    refine ⟨θ',?_⟩
    rw [seg_abs h (p:=fun t => decide (θ' ≤ t)) (p':=fun t => decide (t < θ))
      (fun a ha => by simp only [hs a ha]),
      seg_abs h (p:=fun t => decide (t < θ')) (p':=fun t => decide (θ ≤ t))
      (fun a ha => by simp only [← not_lt (a:=m.t.real a.t) (b:=θ),
        hs a ha,not_le])] at hθ
    exact hθ.symm

theorem excess_iff (h : l'.Perm (l.map m.action)) : Excess l' b ↔ Excess l b :=
  ⟨excess_of h,excess_of (m:=m) (by simpa [Function.comp_def] using (h.map m.action).symm)⟩

namespace Walls
variable {Q : Box} {P : Params} {H : ℝ≥0∞} {r r' : Record} {T : Tile}
    (h : m.Walls r r')
include h

theorem face_word {f : Face} (hf : f.temporal = true) (z : Site) :
    wallWord r' (m.face f) (m.site z) = wallWord r f z := by
  cases f <;> simp only [Face.temporal] at hf <;> try contradiction
  all_goals cases et : m.t.rev <;> simp [wallWord,face,et,h.lo,h.hi]

theorem flux_abs (ha : Admitted P H Q r) (ht : T ∈ allTiles P.B Q) :
    |flux P (m.box Q) r' (m.tile T)| = |flux P Q r T| := by
  rw [h.flux_eq ha ht]
  split <;> simp

theorem bad (ha : Admitted P H Q r) (ht : T ∈ allTiles P.B Q) (u : ℝ) :
    Bad P u (m.box Q) r' (m.tile T) ↔ Bad P u Q r T := by
  have ft : (m.tile T).f.temporal = T.f.temporal := m.face_temp _
  unfold Bad
  rw [ft]
  split
  · rename_i hf
    have hs := m.temp_sites ht hf
    have hw : ∀ z, wallWord r' (m.tile T).f (m.site z) = wallWord r T.f z := h.face_word hf
    have hn := m.site_count hs hw
    have hm := m.site_mobile hs hw
    unfold wallWord at hn hm
    simp only [NP,hn,hm,m.site_card hs,h.flux_abs ha ht]
    rfl
  · exact excess_iff (h.on_tile ha ht)

end Walls
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.excess_iff
#print axioms FH.P84S.Motion.Walls.face_word
#print axioms FH.P84S.Motion.Walls.bad
