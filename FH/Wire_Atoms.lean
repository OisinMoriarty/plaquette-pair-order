/-
Read precisely the physical atoms of a primitive. Keep charge-zero atoms
as well, and use strict time ordering only to prove their uniqueness.
-/
import FH.Wire_Budget
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

def atoms (G : Finset (MkB d J)) := G.filter fun m => m.act.isSome

def demand : MkB d J → Qty
  | .un _ _ a b s => proxy a b s
  | _ => 0

def load (G : Finset (MkB d J)) := ∑ m ∈ atoms G, atV m (demand m)

structure Diagram (G : Finset (MkB d J)) : Prop where
  route : Route G (atoms G) (load G) (heads G).card
  unique : ∀ (x : Pl d) (t : Time J) (a b a' b' : Letter) (s s' : ℤ),
    MkB.un x t a b s ∈ G → MkB.un x t a' b' s' ∈ G →
    MkB.un x t a b s = MkB.un x t a' b' s'
  src : ∀ m ∈ G, m.src = 0 ∨ m.src = 1 ∨ m.src = -1

namespace Batch
variable (B : Batch b ε hor d J)

theorem un_mem {x : Sl d} {t : Time J} {a b' : Letter} {s : ℤ}
    (h : MkB.un x t a b' s ∈ B.G) :
    ∃ k : B.I, x ∈ B.X k ∧ B.A k x = MkB.un x t a b' s := by
  have hm := (Finset.mem_filter.mp h).1
  unfold mkB at hm
  dsimp only at hm
  rcases Finset.mem_union.mp hm with h|h
  · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    rw [dif_pos (B.t k).2] at hk
    obtain ⟨y,hy,hm⟩ := Finset.mem_biUnion.mp hk
    have he : MkB.un x t a b' s = B.A k y := by
      split_ifs at hm <;> simpa [Finset.mem_biUnion,Finset.mem_image,A] using hm
    have hx : x = y := (MkB.un.inj he).1
    subst y
    exact ⟨k,hy,he.symm⟩
  · obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
    split_ifs at hc <;> simp [Finset.mem_biUnion] at hc

theorem atom_set : atoms B.G = Finset.univ.biUnion B.U := by
  ext m
  rw [atoms,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨h,hm⟩
    cases m with
    | ed | ps => contradiction
    | un x t a a' s =>
      obtain ⟨k,hk,he⟩ := B.un_mem h
      exact ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨x,hk,he⟩⟩
  · rintro ⟨k,_,hk⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨B.event_unit k hx,rfl⟩

omit [NeZero J] in
theorem hit_inj {k i : B.I} {x y : Sl d} (he : B.A k x = B.A i y) : k = i ∧ x = y :=
  ⟨B.cfg.2.1.2.injective (congrArg Subtype.val (MkB.un.inj he).2.1),(MkB.un.inj he).1⟩

theorem atom_load : load B.G = ∑ k, B.value k := by
  rw [load,B.atom_set,Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [U,Finset.sum_image]
    · rfl
    · exact fun _ _ _ _ he => (B.hit_inj he).2
  · intro k _ i _ h
    refine Finset.disjoint_left.mpr fun m hm hi => ?_
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hi
    exact h (B.hit_inj he.symm).1

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.atom_load

