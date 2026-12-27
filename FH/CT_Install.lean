/-
Installed marks and free labels of one cube under the shift between two tiles.
Mark lists are matched inside the two windows only. Outside, clock reduction may
wrap a remote mark into the cube, so the window condition is part of the relation.
-/
import FH.CT_Base
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {Q : Box} {G : Finset (MkB d J)} {G' : Finset (MkB e K)}

structure MR (A : Tile d J L) (B : Tile e K L) (G : Finset (MkB d J)) (G' : Finset (MkB e K)) : Prop where
  send : (A.gate B).Sends G G'
  back : (B.gate A).Sends G' G
  win : ∀ z ∈ G, z.cell ∈ A.W
  win' : ∀ z ∈ G', z.cell ∈ B.W

lemma MR.symm (h : A.MR B G G') : B.MR A G' G := ⟨h.back,h.send,h.win',h.win⟩

lemma MR.empty (A : Tile d J L) (B : Tile e K L) : A.MR B ∅ ∅ := by
  constructor <;> simp [Gate.Sends]

open Classical in
lemma MR.union {H H'} (h : A.MR B G G') (m : A.MR B H H') : A.MR B (G∪H) (G'∪H') := by
  have p := Gate.MR.union (a:=A.gate B) ⟨h.send,by rw [gate_rev]; exact h.back⟩ ⟨m.send,by rw [gate_rev]; exact m.back⟩
  refine ⟨p.1,by have := p.2; rwa [gate_rev] at this,?_,?_⟩ <;> intro z hz <;> rcases Finset.mem_union.1 hz with g|g
  exacts [h.win z g,m.win z g,h.win' z g,m.win' z g]

lemma site_cell (x : Pl d) (t : ℝ) : (cellR (x,t) : RC d J).1.1 = x := by
  unfold cellR; split <;> rfl

lemma mark_act {z : MkB d J} {z' : MkB e K} (h : token z' = (A.gate B).tok (token z)) :
    z'.act = z.act.map (A.tick B) := by
  have c : z'.cell = (A.gate B).phi z.cell := congrArg Prod.fst h
  have r : role z' = (role z).slide (A.gate B).k := congrArg Prod.snd h
  cases z with
  | ps x j => cases z' <;> first | rfl | simp [role,Role.slide] at r
  | ed c n b => cases z' <;> first | rfl | simp [role,Role.slide] at r
  | un x u l m s =>
    cases z' with
    | ps x j => simp [role,Role.slide] at r
    | ed c n b => simp [role,Role.slide] at r
    | un x' u' l' m' s' =>
      have q : x' = A.s.xy B.s x := by
        have := congrArg (fun w : RC e K => w.1.1) c
        simp only [MkB.cell,site_cell] at this
        rw [this]
        change A.s.xy B.s (cellR (x,u.1) : RC d J).1.1 = _
        rw [site_cell]
      simp only [role,Role.slide,Role.un.injEq] at r
      obtain ⟨r₁,rfl,rfl,rfl⟩ := r
      subst q
      simp only [MkB.act,Option.map_some,tick,act,List.map_cons,List.map_nil,single]
      rw [r₁]; rfl

lemma mark_safe {z : MkB d J} (h : z.cell ∈ A.W) {a} (g : z.act = some a) : A.Safe a.2 := by
  cases z with
  | ps x j => cases g
  | ed c n b => cases g
  | un x u l m s =>
    have := Option.some.inj g; subst this
    intro v hv
    simp only [uo,List.mem_singleton] at hv
    subst hv
    have w := mem.1 h
    simp only [MkB.cell,Base,site_cell] at w
    exact Axis.site.2 ⟨w.1.wide,w.2.1.wide⟩

lemma MR.unit_safe (h : A.MR B G G') {a} (g : a ∈ unB G) : A.Safe a.2 := by
  obtain ⟨z,m,q⟩ := mem_unB.1 g
  exact mark_safe (h.win z m) q

lemma MR.units (h : A.MR B G G') {a} (g : a ∈ unB G) : A.tick B a ∈ unB G' := by
  obtain ⟨z,m,q⟩ := mem_unB.1 g
  obtain ⟨z',m',r⟩ := h.send z m
  exact mem_unB.2 ⟨z',m',by rw [mark_act r,q]; rfl⟩

lemma act_inj {z z' : MkB d J} {a} (h : z.act = some a) (g : z'.act = some a) : z = z' := by
  cases z <;> cases z' <;> simp only [MkB.act,reduceCtorEq] at h g
  rename_i x u l m s x' u' l' m' s'
  have := h.trans g.symm
  simp only [Option.some.injEq,Prod.mk.injEq,Sum.inr.injEq,List.cons.injEq,and_true] at this
  obtain ⟨p,⟨rfl,rfl,rfl⟩,rfl,_⟩ := this
  rw [Subtype.ext p]

lemma unB_nodup (G : Finset (MkB d J)) : (unB G).Nodup :=
  List.Nodup.filterMap (fun _ _ _ h g => act_inj h g) (Finset.nodup_toList G)

lemma tick_inj {l : List (ℝ × Ac d)} (hs : ∀ a ∈ l, A.Safe a.2) (h : l.Nodup) :
    (l.map (A.tick B)).Nodup :=
  List.Nodup.map_on (fun _ u _ v => no_collision A B (hs _ u) (hs _ v)) h

lemma MR.perm (h : A.MR B G G') : (unB G').Perm ((unB G).map (A.tick B)) := by
  refine (List.perm_ext_iff_of_nodup (unB_nodup _) (tick_inj (fun _ => h.unit_safe) (unB_nodup _))).2 ?_
  intro a
  constructor
  · intro m
    exact List.mem_map.2 ⟨_,h.symm.units m,tick_back A (h.symm.unit_safe m)⟩
  · intro m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 m
    exact h.units hb

namespace Inner
variable (h : A.Inner Q)

lemma label_safe (h : A.Inner Q) (c : Lin Q J d) (i) : A.Safe (.inl (c.1.2.2 i)) :=
  fun u hu => h.base (c.2.2 i u hu)

/-- transport of a free label -/
def lab (h : A.Inner Q) (B : Tile e K L) (c : Lin Q J d) : Lin (A.box B Q) K e :=
  ⟨⟨c.1.1,fun _ => .e,fun i => A.carry B (c.1.2.2 i)⟩,fun _ _ => rfl,
    fun i => (h.inner_units B (h.label_safe c i)).2 (c.2.2 i)⟩

lemma lab_inj (B : Tile e K L) : Function.Injective (h.lab B : Lin Q J d → _) := by
  rintro ⟨⟨n,w,v⟩,hc⟩ ⟨⟨n',w',v'⟩,hc'⟩ q
  have q := congrArg Subtype.val q
  simp only [lab,Sigma.mk.injEq] at q
  obtain ⟨rfl,q⟩ := q
  have q := congrArg Prod.snd (eq_of_heq q)
  apply Subtype.ext
  have r : w = w' := funext fun x => (hc.1 x (h.no_seam x)).trans (hc'.1 x (h.no_seam x)).symm
  have s : v = v' := funext fun i => by
    have := congrArg (B.carry A) (congrFun q i)
    rwa [Safe.carry_back B (fun u hu => h.base (hc.2 i u hu)),
      Safe.carry_back B (fun u hu => h.base (hc'.2 i u hu))] at this
  subst r s; rfl

lemma lab_onto (B : Tile e K L) : Function.Surjective (h.lab B : Lin Q J d → _) := by
  rintro ⟨⟨n,w,v⟩,hc⟩
  have s : ∀ i, B.Safe (.inl (v i)) := fun i u hu => (h.shifted B).base (hc.2 i u hu)
  refine ⟨⟨⟨n,fun _ => .e,fun i => B.carry A (v i)⟩,fun _ _ => rfl,fun i => ?_⟩,?_⟩
  · have := ((h.shifted B).inner_units A (s i)).2 (hc.2 i)
    rwa [box_back] at this
  · apply Subtype.ext
    have r : w = fun _ => .e := funext fun x => hc.1 x ((h.shifted B).no_seam x)
    subst r
    simp only [lab,Safe.carry_back A (s _)]

end Inner
end Tile
#print axioms Tile.MR.perm
#print axioms Tile.Inner.lab_onto
end FH.CT
