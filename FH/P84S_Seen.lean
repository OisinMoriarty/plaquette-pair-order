/-
Transport of Occ as defined in PB_Out. This works on the entire
shifted window. There is no inference that a free event is uniquely
identified by the unordered visible units (false at period two).
-/
import FH.P84S_Actions
import FH.P84S_Path
import FH.P84S_Window
open FH.PA FH.PB FHG
noncomputable section
namespace FH.P84S

abbrev view (d J : ℕ) (X : Finset Cell) (h : History) :=
  h.shift (sA d X) (sT J X)

namespace Motion
def onUnit (m : Motion) (u : Unit1) : Unit1 :=
  ⟨m.site u.x,(m.pair (u.a,u.a')).1,(m.pair (u.a,u.a')).2⟩

structure Observes (m : Motion) (X : Finset Cell) (h : History) (Y : Finset Cell)
    (k : History) : Prop where
  covers : Y = X.image m.cell
  time : m.t.rev = true → ∀ a ∈ h.acts, ∀ j : ℤ, a.t ≠ j
  sees : ∀ a ∈ h.acts, ∀ u ∈ a.us, ∃ b ∈ k.acts,
    b.t = m.t.real a.t ∧ b.pin = a.pin ∧ m.onUnit u ∈ b.us

variable {m : Motion} {X Y : Finset Cell} {h k : History}
    {d : ℕ} [NeZero d] {s : ℝ} {v : Pl d × Letter × Letter}

lemma Observes.floor (o : m.Observes X h Y k) {a : Timed} (ha : a ∈ h.acts) :
    ⌊m.t.real a.t⌋ = m.t.idx 1 ⌊a.t⌋ := by
  cases e : m.t with
  | keep => rfl
  | turn c =>
    apply Sign.open_floor
    intro hp
    exact o.time (by rw [e]; rfl) _ ha ⌊a.t⌋ (sub_eq_zero.mp hp)

lemma Observes.mem (o : m.Observes X h Y k) {a : Timed} (ha : a ∈ h.acts) {x : Site}
    (hx : (x,⌊a.t⌋) ∈ X) : (m.site x,⌊m.t.real a.t⌋) ∈ Y := by
  rw [o.covers, o.floor ha]
  exact Finset.mem_image_of_mem m.cell hx

theorem Observes.visible (o : m.Observes X h Y k) (hs : seen d X h s v) :
    seen d Y k (m.t.real s) (m.unit v) := by
  obtain ⟨a,ha,rfl,u,hu,hx,rfl⟩ := hs
  obtain ⟨b,hb,et,_,hm⟩ := o.sees a ha u hu
  refine ⟨b,hb,et,m.onUnit u,hm,o.mem ha hx,?_⟩
  simp only [unit, onUnit, pl_tp, Prod.mk.eta]

theorem Observes.pinned (o : m.Observes X h Y k) (hs : seenP X h s) :
    seenP Y k (m.t.real s) := by
  obtain ⟨a,ha,rfl,hp,u,hu,hx⟩ := hs
  obtain ⟨b,hb,et,ep,hm⟩ := o.sees a ha u hu
  exact ⟨b,hb,et,ep.trans hp,m.onUnit u,hm,o.mem ha hx⟩

structure Views (m : Motion) (X : Finset Cell) (h : History)
    (Y : Finset Cell) (k : History) : Prop where
  forth : m.Observes X h Y k
  back : m.Observes Y k X h

namespace Views
variable (o : m.Views X h Y k)
include o

theorem symm : m.Views Y k X h := ⟨o.back,o.forth⟩

theorem visible : seen d Y k (m.t.real s) (m.unit v) ↔ seen d X h s v := by
  refine ⟨fun H => ?_,o.forth.visible⟩
  simpa only [Sign.real_real,unit_unit] using o.back.visible H

theorem pinned : seenP Y k (m.t.real s) ↔ seenP X h s := by
  refine ⟨fun H => ?_,o.forth.pinned⟩
  simpa only [Sign.real_real] using o.back.pinned H

lemma is_event {e : EvT d} (he : isEv X h s e) : isEv Y k (m.t.real s) (m.ev e) := by
  refine ⟨fun u => ?_, ?_⟩
  · rw [← m.unit_unit u, o.visible]
    change m.unit (m.unit u) ∈ uo (m.ac (.inl e)) ↔ _
    rw [mem_uo,he.1]
  · change isPn (m.ac (.inl e)) = true ↔ _
    rw [ac_isPn, o.pinned]
    exact he.2

lemma has_event :
    (∃ e : EvT d, isEv Y k (m.t.real s) e) ↔ (∃ e : EvT d, isEv X h s e) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨_,by simpa only [Sign.real_real] using o.symm.is_event he⟩
  · rintro ⟨e,he⟩
    exact ⟨_,o.is_event he⟩

theorem occ_fwd {a : Ac d} (ha : Occ X h s a) : Occ Y k (m.t.real s) (m.ac a) := by
  rcases a with e | p
  · exact o.is_event ha
  · obtain ⟨hn,v,hv,rfl⟩ := ha
    refine ⟨mt o.has_event.mp hn, m.unit v, o.forth.visible hv, ?_⟩
    simp

theorem occ {a : Ac d} :
    Occ Y k (m.t.real s) (m.ac a) ↔ Occ X h s a := by
  refine ⟨fun H => ?_,o.occ_fwd⟩
  simpa only [Sign.real_real,ac_ac] using o.symm.occ_fwd H
end Views
end Motion

namespace Dir
variable (r : Dir) (d J : ℕ) (X : Finset Cell) {h : History}

lemma sees {a : Timed} (ha : a ∈ h.acts) {u : Unit1} (hu : u ∈ a.us) :
    ∃ b ∈ (r.hist h).acts, ∃ v ∈ b.us, (v.x,b.t) = r.point (u.x,a.t) ∧
      b.pin = a.pin ∧ (v.a,v.a') = (r.centred d J X).pair (u.a,u.a') := by
  rcases r with _ | (_ | _)
  · exact ⟨_,List.mem_map_of_mem ha,_,List.mem_reverse.mpr (List.mem_map_of_mem hu),rfl,rfl,rfl⟩
  · exact ⟨_,List.mem_map_of_mem ha,_,List.mem_map_of_mem hu,rfl,rfl,rfl⟩
  · exact ⟨_,List.mem_map_of_mem ha,_,List.mem_map_of_mem hu,rfl,rfl,rfl⟩

theorem observes (hs : r.safe h) :
    (r.centred d J X).Observes (window d J X) (view d J X h)
      (window d J (X.image r.cell)) (view d J (X.image r.cell) (r.hist h)) := by
  refine ⟨r.window_image d J X, ?_, ?_⟩
  · rcases r with _ | (_ | _)
    · exact fun _ => (safe_shift (show RevSafe h from hs) _ _).int
    · intro H; contradiction
    · intro H; contradiction
  · intro a ha u hu
    obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu0,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,v,hv,e,hp,ev⟩ := r.sees d J X ha0 hu0
    have ep := r.shifted_point d J X (u.x,a.t)
    rw [← e] at ep
    refine ⟨_,List.mem_map_of_mem hb, (congrArg Prod.snd ep).symm,hp, ?_⟩
    have eq : (r.centred d J X).onUnit (Unit1.shift (sA d X) u) =
        Unit1.shift (sA d (X.image r.cell)) v := by
      refine (Unit1.mk.injEq _ _ _ _ _ _).mpr ?_
      exact ⟨congrArg Prod.fst ep,congrArg Prod.fst ev.symm,congrArg Prod.snd ev.symm⟩
    rw [eq]
    exact List.mem_map_of_mem hv

theorem views (hs : r.safe h) :
    (r.centred d J X).Views (window d J X) (view d J X h)
      (window d J (X.image r.cell)) (view d J (X.image r.cell) (r.hist h)) := by
  refine ⟨r.observes d J X hs, ?_⟩
  have h' := r.observes d J (X.image r.cell) (back_safe hs)
  rw [centred_symm, image_twice, back_hist hs] at h'
  exact h'

end Dir
end FH.P84S
#print axioms FH.P84S.Motion.Views.visible
#print axioms FH.P84S.Motion.Views.is_event
#print axioms FH.P84S.Motion.Views.occ
#print axioms FH.P84S.Dir.views
