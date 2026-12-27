import FH.P84T_Small
import FH.U_T1
noncomputable section
namespace P84T
open FH Classical FH.RiskF
open FHG.Anchor (Copy)

variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

def Both (d J : ℕ) (Q : Box) (G : FHG.Graph) (e : Fin G.E) :=
  hit d J Q (tip G e false) ∧ hit d J Q (tip G e true)

def Across (d J : ℕ) (Q : Box) (G : FHG.Graph) (e : Fin G.E) :=
  ¬ (hit d J Q (tip G e false) ↔ hit d J Q (tip G e true))

structure Cut (A : Fold d J G) (W : Window G) (Q : Box) : Prop where
  small : Small d J Q
  cover : A.Covers W Q

namespace Cut
variable (C : Cut A W Q)
abbrev localG (A : Fold d J G) (W : Window G) := (A.plan W).graph

def wall (A : Fold d J G) (W : Window G) (i : Fin W.size) (Q : Box) :=
  ∃ b, (tip (localG A W) i b).In Q

theorem touches {i : Fin W.size} (v : wall A W i Q) :
    A.touches (W.src i).2 (W.src i).1 Q := by
  obtain ⟨b,h⟩ := v
  exact ⟨b,(A.tip_eq W i b) ▸ h⟩

include C

theorem inject {i k : Fin W.size} (v : wall A W i Q) (w : wall A W k Q)
    (e : (W.src i).2 = (W.src k).2) : i = k := by
  have p := touches v
  rw [e] at p
  exact W.src.injective (Prod.ext (A.unique C.small p (touches w)) e)

theorem images {i : Fin W.size} (v : wall A W i Q) (b : Bool) :
    hit d J Q (tip G (W.src i).2 b) ↔ (tip (localG A W) i b).In Q := by
  rw [A.hit_iff C.small (touches v),A.tip_eq]

theorem locate {e : Fin G.E} {b : Bool} (h : hit d J Q (tip G e b)) :
    ∃ i : Fin W.size, (W.src i).2 = e ∧ wall A W i Q := by
  obtain ⟨c,t⟩ := h
  obtain ⟨i,r⟩ := C.cover (c,addr G e b) t e b rfl
  refine ⟨i,congrArg Prod.snd r,b,?_⟩
  rw [A.tip_eq,r]
  simpa only [Fold.endAt,sub_add_cancel] using t

theorem full_iff {i : Fin W.size} (v : wall A W i Q) :
    Both d J Q G (W.src i).2 ↔ FHG.Full Q (localG A W) i :=
  and_congr (C.images v false) (C.images v true)

theorem cross_iff {i : Fin W.size} (v : wall A W i Q) :
    Across d J Q G (W.src i).2 ↔ FHG.Crossing Q (localG A W) i :=
  not_congr (iff_congr (C.images v false) (C.images v true))

theorem unique_cross {e : Fin G.E} (h : Across d J Q G e) :
    ∃! i : Fin W.size, (W.src i).2 = e ∧ FHG.Crossing Q (localG A W) i := by
  have p : ∃ b, hit d J Q (tip G e b) := by
    by_cases t : hit d J Q (tip G e false)
    · exact ⟨false,t⟩
    exact ⟨true,by by_contra q; exact h (iff_of_false t q)⟩
  obtain ⟨b,hb⟩ := p
  obtain ⟨i,r,v⟩ := C.locate hb
  exact ⟨i,⟨r,(C.cross_iff v).mp (r.symm ▸ h)⟩,fun k z =>
    C.inject (touching z.2) v (z.1.trans r.symm)⟩

theorem full_count :
    FHG.nFull Q (localG A W) = (Finset.univ.filter (Both d J Q G)).card := by
  refine Finset.card_bij (fun i _ => (W.src i).2) ?_ ?_ ?_
  · intro i hi
    have v : FHG.Full Q (localG A W) i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C.full_iff ⟨false,v.1⟩).mpr v⟩
  · intro i hi k hk e
    exact C.inject ⟨false,(Finset.mem_filter.mp hi).2.1⟩ ⟨false,(Finset.mem_filter.mp hk).2.1⟩ e
  · intro e he
    have v := (Finset.mem_filter.mp he).2
    obtain ⟨i,r,z⟩ := C.locate v.1
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C.full_iff z).mp (r.symm ▸ v)⟩,r⟩

theorem cross_count :
    (Finset.univ.filter (FHG.Crossing Q (localG A W))).card =
      (Finset.univ.filter (Across d J Q G)).card := by
  refine Finset.card_bij (fun i _ => (W.src i).2) ?_ ?_ ?_
  · intro i hi
    have v := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(C.cross_iff (touching v)).mpr v⟩
  · intro i hi k hk e
    exact C.inject (touching (Finset.mem_filter.mp hi).2) (touching (Finset.mem_filter.mp hk).2) e
  · intro e he
    obtain ⟨i,⟨r,v⟩,_⟩ := C.unique_cross (Finset.mem_filter.mp he).2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,r⟩

#print axioms inject
#print axioms locate
#print axioms unique_cross
#print axioms full_count
#print axioms cross_count
end Cut
end P84T
