import FH.P84T_Assign
noncomputable section
namespace P84T
open FH Classical Cut
open FHG.Anchor (Copy)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

def Shield (d J : ℕ) (Q R : Box) : Prop :=
  ∀ v, hit d J Q v → ¬Near R v

theorem hit_image (v : FHG.Node) (c : Copy) :
    hit d J Q (image d J c v) ↔ hit d J Q v := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+c,by rw [image_add];exact h⟩
  rintro ⟨k,h⟩
  exact ⟨k-c,by rw [← image_add,sub_add_cancel];exact h⟩

theorem Fold.available (h : A.Covers W R) {e : Fin G.E} {c : Copy}
    (t : A.touches e c R) : ∃ i, W.src i = (c,e) := by
  obtain ⟨b,z⟩ := t
  simpa using h (c+A.wind e b,addr G e b) z e b rfl

theorem Shield.clear (s : Shield d J Q R) {e : Fin G.E} {c : Copy}
    (t : A.touches e c R) (b : Bool) : ¬hit d J Q (tip G e b) :=
  fun h => s _ ((hit_image _ _).mpr h) (A.close t b)

namespace Cut
variable (C : Cut A W Q)

def reserve (i : Fin W.size) (k : Key C.after.graph) :=
  W.src i = (k.1,old d J Q G k.2)

theorem window (B : Fold d J C.after.graph) :
    ∃ M : Window C.after.graph, Wide B M ∧ Holds M C.reserve := by
  apply arrange
  · intro i k l a b
    have e := a.symm.trans b
    exact Prod.ext (Prod.mk.inj e).1 (inj (Prod.mk.inj e).2)
  intro i j k a b
  exact W.src.injective (a.trans b.symm)

theorem untouched (e : Count d J Q G) (b : Bool)
    (t : ¬hit d J Q (tip G (old d J Q G e) b)) :
    tip C.after.graph e b = tip G (old d J Q G e) b ∧
      C.nextWind e b = A.wind (old d J Q G e) b := by
  rw [Plan.at_tip]
  change vertex A W Q (C.target e b) = _ ∧ _
  unfold nextWind target
  rw [dif_neg t];exact ⟨rfl,rfl⟩

end Cut
namespace Exit
variable (X : Exit A W Q fee)

theorem changed (e : Count d J Q G) (b : Bool) :
    hit d J Q (tip X.toCut.after.graph e b) ↔ hit d J Q (tip G (old d J Q G e) b) := by
  by_cases h : hit d J Q (tip G (old d J Q G e) b)
  · refine iff_of_true ?_ h
    rw [Plan.at_tip]
    change hit d J Q (vertex A W Q (X.toCut.target e b))
    rw [target,dif_pos h]
    exact reduced_hit (X.cap_inside (X.toCut.fresh (hit_cross h)).property)
  rw [(X.toCut.untouched e b h).1]

theorem kept_end (e : Count d J Q G) (c : Copy) (b : Bool)
    (h : ¬hit d J Q (tip G (old d J Q G e) b)) :
    X.recut.endAt e c b = A.endAt (old d J Q G e) c b := by
  obtain ⟨a,k⟩ := X.toCut.untouched e b h
  change image d J (c + X.toCut.nextWind e b) (tip X.toCut.after.graph e b) = _
  rw [a,k];rfl

theorem same_visible (s : Shield d J Q R) (e : Count d J Q G) (c : Copy)
    (v : A.touches (old d J Q G e) c R ∨ X.recut.touches e c R) (b : Bool) :
    X.recut.endAt e c b = A.endAt (old d J Q G e) c b := by
  apply X.kept_end
  rcases v with t|t
  · exact s.clear t b
  exact mt (X.changed e b).mpr (s.clear t b)

#print axioms hit_image
#print axioms Fold.available
#print axioms Shield.clear
#print axioms Cut.window
#print axioms Cut.untouched
#print axioms changed
#print axioms kept_end
#print axioms same_visible
end Exit
end P84T
