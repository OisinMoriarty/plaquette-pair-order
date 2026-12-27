import FH.P84T_Caps
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

namespace Cut
abbrev Out (d J : ℕ) (Q : Box) (G : FHG.Graph) :=
  {v : Fin G.N // ¬hit d J Q (G.node v)}
abbrev New (A : Fold d J G) (W : Window G) (Q : Box) :=
  {i : Fin W.size // FHG.Crossing Q (localG A W) i}
abbrev Place (A : Fold d J G) (W : Window G) (Q : Box) :=
  Out d J Q G ⊕ New A W Q

variable (C : Cut A W Q)

def left (d J : ℕ) (Q : Box) (G : FHG.Graph) :=
  Finset.univ.filter fun e => ¬ Both d J Q G e

def kept (d J : ℕ) (Q : Box) (G : FHG.Graph) :=
  (left d J Q G).equivFin.symm

abbrev Count (d J : ℕ) (Q : Box) (G : FHG.Graph) := Fin (left d J Q G).card

def old (d J : ℕ) (Q : Box) (G : FHG.Graph) (e : Count d J Q G) := (kept d J Q G e).val

theorem inj : Function.Injective (old d J Q G) :=
  fun _ _ h => (kept d J Q G).injective (Subtype.ext h)

theorem not_both (e : Count d J Q G) : ¬Both d J Q G (old d J Q G e) :=
  (Finset.mem_filter.mp (kept d J Q G e).property).2

theorem kept_iff (e : Fin G.E) : (∃ i, old d J Q G i = e) ↔ ¬Both d J Q G e := by
  constructor
  · rintro ⟨i,rfl⟩;exact not_both i
  intro t
  obtain ⟨i,r⟩ := (kept d J Q G).surjective ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
  exact ⟨i,congrArg Subtype.val r⟩

theorem hit_cross {e : Count d J Q G} {b : Bool}
    (h : hit d J Q (tip G (old d J Q G e) b)) :
    Across d J Q G (old d J Q G e) := by
  intro t; apply not_both e
  cases b
  · exact ⟨h,t.mp h⟩
  · exact ⟨t.mpr h,h⟩

def fresh {e : Fin G.E} (h : Across d J Q G e) : New A W Q :=
  ⟨(C.unique_cross h).exists.choose,(C.unique_cross h).exists.choose_spec.2⟩

theorem fresh_eq {e : Fin G.E} (h : Across d J Q G e) :
    (W.src (C.fresh h).val).2 = e := (C.unique_cross h).exists.choose_spec.1

def target (e : Count d J Q G) (b : Bool) : Place A W Q :=
  if h : hit d J Q (tip G (old d J Q G e) b) then .inr (C.fresh (hit_cross h))
  else .inl ⟨addr G (old d J Q G e) b,h⟩

theorem out_iff (e : Count d J Q G) (b : Bool) (v : Out d J Q G) :
    C.target e b = .inl v ↔ addr G (old d J Q G e) b = v.val := by
  unfold target
  split
  next h =>
    refine iff_of_false (by simp) (fun u => v.property ?_)
    rw [← u];exact h
  simp [Subtype.ext_iff]

theorem new_iff (e : Count d J Q G) (b : Bool) (v : New A W Q) :
    C.target e b = .inr v ↔ old d J Q G e = (W.src v.val).2 ∧
      hit d J Q (tip G (W.src v.val).2 b) := by
  unfold target
  split
  next h =>
    rw [Sum.inr.injEq]
    constructor
    · rintro rfl
      rw [C.fresh_eq];exact ⟨rfl,h⟩
    intro t
    exact Subtype.ext (C.inject (touching (C.fresh (hit_cross h)).property)
      (touching v.property) ((C.fresh_eq _).trans t.1))
  next h =>
    exact iff_of_false (by simp) (fun u => h (u.1.symm ▸ u.2))

def vertex (A : Fold d J G) (W : Window G) (Q : Box) : Place A W Q → FHG.Node
  | .inl v => G.node v.val
  | .inr i => reduce d J (cap A W Q i.val)

def after : Plan (Place A W Q) where
  size := (left d J Q G).card
  node := vertex A W Q
  addr := C.target
  orig e b := P84T.orig G (old d J Q G e) b
  n e := (G.edge (old d J Q G e)).ne
  p e := (G.edge (old d J Q G e)).pe
  loc e := (G.edge (old d J Q G e)).locHd
  fee e := (G.edge (old d J Q G e)).charge

theorem count : C.after.graph.E + FHG.nFull Q (localG A W) = G.E := by
  rw [C.full_count]
  change (left d J Q G).card + _ = _
  rw [left,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl (g:=fun _ => 1) (fun i _ => by split_ifs <;> simp_all)).trans (by simp)

#print axioms kept_iff
#print axioms out_iff
#print axioms new_iff
#print axioms count
end Cut
end P84T
