/-
A wall record has only crossing half-actions. The wall correspondence
ignores list order and retains multiplicities, endpoints, and both
letters at every unit.
-/
import FH.P84S_Tile
open scoped ENNReal
noncomputable section
namespace FH.P84S

def contact (Q : Box) (x : Site) : Face → Prop
  | .x1lo => x.1 = Q.x1
  | .x1hi => x.1 = Q.x1 + Q.L1 - 1
  | .x2lo => x.2 = Q.x2
  | .x2hi => x.2 = Q.x2 + Q.L2 - 1
  | _ => False

def Half (Q : Box) (a : Action) : Prop :=
  a.u.x ∈ Q.sites ∧ a.t ∈ Set.Ioo Q.t0 Q.t1 ∧ |a.u.dn| = 1 ∧
  a.foot = faceFoot a.f a.u.x a.t ∧ contact Q a.u.x a.f

theorem formed_iff {Q : Box} {r : Record} (hk : ∀ a ∈ r.acts, a.kind = .half) :
    WellFormed Q r ↔ ∀ a ∈ r.acts, Half Q a := by
  unfold WellFormed Half
  refine forall_congr' fun a => forall_congr' fun h => ?_
  cases hf : a.f <;> simp [hk a h,Face.temporal,faceFoot,contact,Set.mem_Ioo] <;> tauto

namespace Motion
variable (m : Motion)

def u1 (u : Unit1) : Unit1 :=
  ⟨m.site u.x,(m.pair (u.a,u.a')).1,(m.pair (u.a,u.a')).2⟩

def action (a : Action) : Action :=
  ⟨m.t.real a.t,m.u1 a.u,m.face a.f,
   ((m.fstAxis a.f).real a.foot.1,(m.sndAxis a.f).real a.foot.2),a.kind⟩

@[simp] lemma u1_u1 (u : Unit1) : m.u1 (m.u1 u) = u := by simp [u1]
@[simp] lemma action_action (a : Action) : m.action (m.action a) = a := by simp [action]

theorem action_foot {a : Action} (h : a.foot = faceFoot a.f a.u.x a.t) :
    (m.action a).foot = faceFoot (m.face a.f) (m.site a.u.x) (m.t.real a.t) := by
  simp only [action,h]
  cases hf : a.f <;> simp only [face] <;> split <;>
    simp [faceFoot,site,fstAxis,sndAxis,Face.temporal,Sign.int_idx]

theorem action_dn (a : Action) : (m.action a).u.dn = m.sign a.u.dn := by
  cases e : m.t.rev <;> simp [action,u1,Unit1.dn,sign,pair,e]

theorem action_dpar (a : Action) :
    (m.action a).u.dpar = if m.t.rev then -a.u.dpar else a.u.dpar := by
  cases e : m.t.rev <;> simp [action,u1,Unit1.dpar,pair,e]

theorem boundary (Q : Box) (x : Site) (f : Face) (h : contact Q x f) :
    contact (m.box Q) (m.site x) (m.face f) := by
  cases f <;> simp only [contact] at h <;> try contradiction
  all_goals
    first
    | solve | cases e : m.x <;> simp [face,box,site,contact,e,Sign.idx,Sign.rev,Sign.start] <;> omega
    | solve | cases e : m.y <;> simp [face,box,site,contact,e,Sign.idx,Sign.rev,Sign.start] <;> omega

theorem half {Q : Box} {a : Action} (h : Half Q a) : Half (m.box Q) (m.action a) := by
  exact ⟨(m.sites Q _).mpr h.1,(m.times Q _).mpr h.2.1,
    by rw [action_dn]; simp [sign,h.2.2.1,apply_ite abs],
    m.action_foot h.2.2.2.1,m.boundary _ _ _ h.2.2.2.2⟩

structure Walls (r r' : Record) : Prop where
  words : ∀ z, (r'.wlo (m.site z),r'.whi (m.site z)) = m.pair (r.wlo z,r.whi z)
  halves : ∀ a ∈ r.acts, a.kind = .half
  actions : r'.acts.Perm (r.acts.map m.action)

namespace Walls
variable {m} {r r' : Record} (w : m.Walls r r')
include w

theorem get {a : Action} (ha : a ∈ r'.acts) : ∃ b ∈ r.acts, m.action b = a :=
  List.mem_map.mp (w.actions.mem_iff.mp ha)

theorem halves' (a : Action) (ha : a ∈ r'.acts) : a.kind = .half := by
  obtain ⟨b,hb,rfl⟩ := w.get ha
  exact w.halves b hb

theorem symm : m.Walls r' r := by
  refine ⟨fun z => ?_,w.halves',?_⟩
  · have h := w.words (m.site z)
    rw [site_site] at h
    rw [h,pair_pair]
  · simpa [Function.comp_def] using (w.actions.map m.action).symm

theorem formed {Q : Box} (h : WellFormed Q r) : WellFormed (m.box Q) r' := by
  refine (formed_iff w.halves').mpr fun a ha => ?_
  obtain ⟨b,hb,rfl⟩ := w.get ha
  exact m.half ((formed_iff w.halves).mp h b hb)

theorem on_tile {P : Params} {H : ℝ≥0∞} {Q : Box} {T : Tile}
    (ha : Admitted P H Q r) (ht : T ∈ allTiles P.B Q) :
    (onTile (m.box Q) r' (m.tile T)).Perm ((onTile Q r T).map m.action) := by
  classical
  unfold onTile
  refine (w.actions.filter _).trans ?_
  rw [List.filter_map]
  have e (a : Action) (h : a ∈ r.acts) :
      ((m.action a).f = (m.tile T).f ∧ (m.action a).foot ∈ (m.tile T).region (m.box Q)) ↔
      (a.f = T.f ∧ a.foot ∈ T.region Q) := by
    have hft := ((formed_iff w.halves).mp ha.1 a h).2.2.2.1
    have hff : (m.action a).f = (m.tile T).f ↔ a.f = T.f :=
      (Function.LeftInverse.injective (m.face_face)).eq_iff
    rw [hff]
    refine and_congr_right fun he => ?_
    rw [m.action_foot hft,hft,he]
    exact m.region ha h ht
  exact List.Perm.of_eq (congrArg (List.map m.action)
    (List.filter_congr fun a h => by simp only [Function.comp_apply,e a h]))

end Walls
end Motion
end FH.P84S
#print axioms FH.P84S.formed_iff
#print axioms FH.P84S.Motion.action_dn
#print axioms FH.P84S.Motion.Walls.symm
#print axioms FH.P84S.Motion.Walls.formed
#print axioms FH.P84S.Motion.Walls.on_tile
