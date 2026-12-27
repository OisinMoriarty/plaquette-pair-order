import FH.P84T_Place
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy)
attribute [local irreducible] FHG.cps
variable {d J n : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

theorem extend_assignment {α β : Type} [Fintype α] [Fintype β] (f g : α ↪ β) :
    ∃ p : Equiv.Perm β, ∀ a, p (f a) = g a := by
  let e := f.toEquivRange.symm.trans g.toEquivRange
  refine ⟨e.extendSubtype, fun a => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (show f a ∈ Set.range f from ⟨a,rfl⟩)]
  change (e (f.toEquivRange a)).val = g a
  rw [show e (f.toEquivRange a) = g.toEquivRange a by simp [e]]
  rfl

abbrev Key (G : FHG.Graph) := Copy × Fin G.E

def demand (A : Fold d J G) : Finset (Key G) :=
  ((FHG.cps 1).toFinset ×ˢ (Finset.univ : Finset (Fin G.E × Bool))).image
    fun x => (x.1 - A.wind x.2.1 x.2.2,x.2.1)

theorem in_demand (A : Fold d J G) {c : Copy} (hc : c ∈ FHG.cps 1) (e b) :
    (c - A.wind e b,e) ∈ demand A :=
  Finset.mem_image.mpr ⟨(c,e,b),Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr hc,Finset.mem_univ _⟩,rfl⟩

def Holds (B : Window G) (r : Fin n → Key G → Prop) :=
  ∀ i k, r i k → ∃ j, i.val = j.val ∧ B.src j = k

theorem arrange (A : Fold d J G) (r : Fin n → Key G → Prop)
    (funct : ∀ i k l, r i k → r i l → k = l)
    (inj : ∀ i j k, r i k → r j k → i = j) :
    ∃ B : Window G, Wide A B ∧ Holds B r := by
  by_cases t : Nonempty (Fin G.E)
  · let D := {i : Fin n // ∃ k, r i k}
    let val : D → Key G := fun i => i.property.choose
    have good (i : D) : r i.val (val i) := i.property.choose_spec
    have uniq : Function.Injective val := fun i j h => Subtype.ext
      (inj _ _ _ (good i) (h.symm ▸ good j))
    let extra : Fin n ↪ Key G := ⟨fun i => ((i.val,0,0),t.some),by
      intro i j p
      exact Fin.ext (Int.ofNat_injective (congrArg (fun k : Key G => k.1.1) p))⟩
    let S := (Finset.univ.map extra ∪ demand A) ∪ Finset.univ.image val
    have h : n ≤ S.card := by
      have l : Finset.univ.map extra ⊆ S :=
        fun _ p => Finset.mem_union_left _ (Finset.mem_union_left _ p)
      simpa using Finset.card_le_card l
    let f : D ↪ Fin S.card := ⟨fun i => Fin.castLE h i.val,by
      intro i j e
      exact Subtype.ext (Fin.ext (congrArg (@Fin.val S.card) e))⟩
    let lift (i : D) : S := ⟨val i,Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,rfl⟩)⟩
    let g : D ↪ Fin S.card := ⟨fun i => S.equivFin (lift i),fun i j p =>
      uniq (congrArg Subtype.val (S.equivFin.injective p))⟩
    obtain ⟨p,u⟩ := extend_assignment f g
    let B : Window G := ⟨S.card,⟨fun i => (S.equivFin.symm (p i)).val,fun _ _ a =>
      p.injective (S.equivFin.symm.injective (Subtype.ext a))⟩⟩
    refine ⟨B,?_,?_⟩
    · intro c m e b
      let k : S := ⟨_,Finset.mem_union_left _ (Finset.mem_union_right _ (in_demand A m e b))⟩
      refine ⟨p.symm (S.equivFin k),?_⟩
      change (S.equivFin.symm (p (p.symm (S.equivFin k)))).val = k.val
      simp
    intro i k a
    let z : D := ⟨i,k,a⟩
    refine ⟨f z,rfl,?_⟩
    change (S.equivFin.symm (p (f z))).val = k
    rw [u]
    change (S.equivFin.symm (S.equivFin (lift z))).val = k
    rw [Equiv.symm_apply_apply]
    exact funct i _ _ (good z) a
  have z : IsEmpty (Fin G.E) := not_nonempty_iff.mp t
  exact ⟨⟨0,⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩,fun _ _ e => isEmptyElim e,
    fun _ k => isEmptyElim k.2⟩

#print axioms extend_assignment
#print axioms in_demand
#print axioms arrange
end P84T
