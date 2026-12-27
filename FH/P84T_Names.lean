import FH.P84T_Retain
noncomputable section
namespace P84T
open FH Classical Cut
open FHG.Anchor (Copy)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W : Window G}
  {s : Set V3} {x : V3} {u : ℝ}

abbrev Names (G : FHG.Graph) := Fin G.E ↪ ℕ

def Sparse (d J : ℕ) (s : Set V3) : Prop := ∀ (v : FHG.Node) (c k : Copy),
  FHG.pt (image d J c v) ∈ s → FHG.pt (image d J k v) ∈ s → c = k

theorem sparse_box (a : 2*u < d) (b : 2*u < J) : Sparse d J (Q3 x u) := by
  intro v c k t r
  simp only [Q3,FHG.pt,Set.mem_setOf_eq,image_site,image_time,space,clock,Prod.fst_add,Prod.snd_add,
    Int.cast_add,Int.cast_mul,Int.cast_natCast] at t r
  exact Prod.ext (uniq_coord (by positivity) a t.1 r.1)
    (Prod.ext (uniq_coord (by positivity) a t.2.1 r.2.1) (uniq_coord (by positivity) b t.2.2 r.2.2))

def Scope (A : Fold d J G) (s : Set V3) (k : Key G) : Prop :=
  FHG.pt (A.endAt k.2 k.1 false) ∈ s

def Tracks (A : Fold d J G) (W : Window G) (L : Names G) (s : Set V3) :=
  ∀ i, Scope A s (W.src i) → i.val = L (W.src i).2

theorem Sparse.single (h : Sparse d J s) {k l : Key G} (a : Scope A s k) (b : Scope A s l)
    (e : k.2 = l.2) : k = l := by
  unfold Scope Fold.endAt at a b
  rw [e] at a
  exact Prod.ext (add_right_cancel (h _ _ _ a b)) e

theorem assign_names (h : Sparse d J s) (A : Fold d J G) (W : Window G) :
    ∃ L : Names G, Tracks A W L s := by
  let p (e : Fin G.E) := ∃ i, Scope A s (W.src i) ∧ (W.src i).2 = e
  let f (e : Fin G.E) := if t : p e then t.choose.val else W.size + e.val
  have got (i : Fin W.size) (m : Scope A s (W.src i)) : i.val = f (W.src i).2 := by
    have t : p (W.src i).2 := ⟨i,m,rfl⟩
    rw [show f (W.src i).2 = t.choose.val by unfold f;rw [dif_pos t]]
    exact congrArg Fin.val (W.src.injective (h.single m t.choose_spec.1 t.choose_spec.2.symm))
  refine ⟨⟨f,?_⟩,got⟩
  intro e l t
  unfold f at t
  split at t <;> split at t
  next a b =>
    exact a.choose_spec.2.symm.trans
      ((congrArg (fun i => (W.src i).2) (Fin.ext t)).trans b.choose_spec.2)
  next a _ => have := a.choose.isLt; omega
  next _ b => have := b.choose.isLt; omega
  next _ _ => exact Fin.ext (Nat.add_left_cancel t)

theorem realize (h : Sparse d J s) (A : Fold d J G) (L : Names G) :
    ∃ W : Window G, Wide A W ∧ Tracks A W L s := by
  let n := Finset.univ.sup (fun e => L e) + 1
  have hn (e : Fin G.E) : L e < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=fun i => L i) (Finset.mem_univ e))
  let p (i : Fin n) (k : Key G) := i.val = L k.2 ∧ Scope A s k
  have u : ∀ i k l, p i k → p i l → k = l :=
    fun _ _ _ a b => h.single a.2 b.2 (L.injective (a.1.symm.trans b.1))
  have v : ∀ i j k, p i k → p j k → i = j :=
    fun _ _ _ a b => Fin.ext (a.1.trans b.1.symm)
  obtain ⟨W,r,t⟩ := arrange A p u v
  refine ⟨W,r,fun i m => ?_⟩
  obtain ⟨j,a,b⟩ := t ⟨_,hn (W.src i).2⟩ (W.src i) ⟨rfl,m⟩
  exact (congrArg Fin.val (W.src.injective b)).symm.trans a.symm

def Labels (A : Fold d J G) (W : Window G) (L : Names G) (Q : Box) :=
  ∀ i, wall A W i Q → i.val = L (W.src i).2

theorem Tracks.labels {L : Names G} (r : Tracks A W L s)
    (a : ∀ z ∈ Q.set, Q3 z 8 ⊆ s) : Labels A W L Q := by
  intro i v
  obtain ⟨z,u,t⟩ := A.close (touches v) false
  exact r i (a _ u t)

theorem Tracks.box {L : Names G} {v : ℝ} (r : Tracks A W L (Q3 x u))
    (l : Q.set ⊆ Q3 x v) (a : 8+v ≤ u) : Labels A W L Q :=
  r.labels fun _ p _ m => RiskF.spot_add m (l p) a

#print axioms sparse_box
#print axioms Sparse.single
#print axioms assign_names
#print axioms realize
#print axioms Tracks.labels
#print axioms Tracks.box
end P84T
