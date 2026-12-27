import FH.P84T_Window
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor
open FHG (liftWindow cps)
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}

def shell (G : FHG.Graph) : Window G where
  size := keys.length * G.E
  src := finProdFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.prodMap ⟨keys.get,fun _ _ h => nd2.get_inj_iff.mp h⟩
      (Function.Embedding.refl _))

theorem src_shell (G : FHG.Graph) (i : Index) (e : Fin G.E) :
    (shell G).src (label G i e) = (keys.get i,e) := by simp [shell,label]

theorem found (G : FHG.Graph) (c : Copy) (u : c ∈ keys) (e : Fin G.E) :
    ∃ i, (shell G).src i = (c,e) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
  exact ⟨label G i e,src_shell G i e⟩

theorem projected {c : Copy} {v : Fin G.N} (h : FHGR.U.GraphOkT d J G) (u : Inner d J Q)
    (i : (image d J c (G.node v)).In Q) : c ∈ cps 1 := by
  rw [raw_image h.toGraphOkT] at i
  exact inside h.toGraphOkT u i

theorem complete (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (u : Inner d J Q) :
    (initial h).Covers (shell G) Q := by
  intro v hv e b _
  exact found G _ (difference (projected h u hv) (initial_wind h p e b)) _

def full (h : FHGR.U.GraphOkT d J G) := ((initial h).plan (shell G)).graph

theorem valid (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (u : Inner d J Q) :
    FHGR.U.GraphOk Q (full h) :=
  (initial h).graph_ok (shell G) (complete h p u)

theorem full_tip (h : FHGR.U.GraphOkT d J G) (i : Index) (e : Fin G.E) (b : Bool) :
    tip (full h) (label G i e) b =
    image d J (keys.get i + (initial h).wind e b) (tip G e b) := by
  unfold full
  rw [Plan.at_tip]
  simp only [Fold.plan,Fold.node,src_shell]
  rfl

theorem legacy_tip (h : FHGR.U.GraphOkT d J G) (i : Index) (e : Fin G.E) (b : Bool) :
    tip (liftWindow d J G) (label G i e) b =
      if keys.get i + (initial h).wind e b ∈ keys then
        tip (full h) (label G i e) b else dummy d J := by
  rw [full_tip]
  have a := step_pair d J G i e
  dsimp only at a
  have t : tip (liftWindow d J G) (label G i e) b =
      (liftWindow d J G).node (ix G (keys.get i + (initial h).wind e b) (addr G e b)) := by
    cases b
    · exact congrArg _ a.1
    · exact congrArg _ a.2.1
  rw [t,at_index,← raw_image h.toGraphOkT]
  rfl

theorem first_zero (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (e : Fin G.E) :
    (initial h).wind e false = 0 := by
  change offset d J (G.edge e).tl₀ = 0
  rw [p e]
  obtain ⟨s,t⟩ := h.dom (G.edge e).tl
  rw [R4.mem_bx] at s
  exact Prod.ext (Int.ediv_eq_zero_of_lt s.1.1 s.1.2)
    (Prod.ext (Int.ediv_eq_zero_of_lt s.2.1 s.2.2) (recover (k:=0) t (by simp)))

theorem sibling (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (e : Fin G.E)
    (a : Copy) (b c : Bool) (z : a + (initial h).wind e b ∈ cps 1) :
    a + (initial h).wind e c ∈ keys := by
  have q := initial_wind h p e true
  have w := first_zero h p e
  cases b <;> cases c <;> try simp only [w,add_zero] at z ⊢
  · exact in_two z
  · rw [R4.mem_cps (by norm_num)] at z q ⊢
    simp only [Prod.fst_add,Prod.snd_add]; omega
  · simpa using difference z q
  · exact in_two z

theorem visible (h : FHGR.U.GraphOkT d J G) (u : Inner d J Q)
    (i : Index) (e : Fin G.E) (b : Bool) :
    (tip (liftWindow d J G) (label G i e) b).In Q ↔
      (tip (full h) (label G i e) b).In Q := by
  rw [legacy_tip h]
  split
  · rfl
  next a =>
    refine iff_of_false (fun k => ?_) (fun k => ?_)
    · have z := (u _ k).1.2
      change (100*d:ℤ) < 2*d at z
      omega
    · rw [full_tip] at k
      exact a (in_two (projected h u k))

theorem slide_zero (v : FHG.Node) : slide 0 0 v = v := by
  cases v <;> simp [slide]

theorem matched (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (u : Inner d J Q)
    (i : Index) (e : Fin G.E) (b : Bool) (v : (tip (full h) (label G i e) b).In Q) :
    Match 0 0 (liftWindow d J G) (full h) (label G i e) (label G i e) := by
  rw [full_tip] at v
  have z := projected h u v
  refine ⟨rfl,?_,?_,?_⟩
  · intro c
    rw [slide_zero,legacy_tip h,if_pos (sibling h p e (keys.get i) b c z)]
  · rw [(step_pair d J G i e).2.2.2]
    change (G.edge ((shell G).src (label G i e)).2).ne = _
    rw [src_shell]
  · rw [(step_pair d J G i e).2.2.1]
    change (G.edge ((shell G).src (label G i e)).2).pe = _
    rw [src_shell]

open FH.RiskH.Translate
theorem zero_shift (Q : Box) : shift 0 0 Q = Q := by simp [shift]

theorem touching {B : FHG.Graph} {e : Fin B.E} (c : FHG.Crossing Q B e) :
    ∃ b, (tip B e b).In Q := by
  by_cases m : (B.node (B.edge e).tl).In Q
  · exact ⟨false,m⟩
  exact ⟨true,by by_contra z; exact c (iff_of_false m z)⟩

theorem paired (h : FHGR.U.GraphOkT d J G) (p : Rooted G) (u : Inner d J Q) :
    Pairs Q 0 0 (liftWindow d J G) (full h) := by
  constructor
  · intro l c
    obtain ⟨⟨i,e⟩,rfl⟩ := (finProdFinEquiv (m:=keys.length) (n:=G.E)).surjective l
    obtain ⟨b,v⟩ := touching c
    exact ⟨_,matched h p u i e b ((visible h u i e b).mp v)⟩
  intro l c
  rw [zero_shift] at c
  obtain ⟨⟨i,e⟩,rfl⟩ := (finProdFinEquiv (m:=keys.length) (n:=G.E)).surjective l
  obtain ⟨b,v⟩ := touching c
  exact ⟨_,matched h p u i e b v⟩

#print axioms complete
#print axioms valid
#print axioms full_tip
#print axioms legacy_tip
#print axioms first_zero
#print axioms sibling
#print axioms visible
#print axioms matched
#print axioms paired
end P84T
