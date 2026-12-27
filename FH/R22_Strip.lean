import FH.R22_BandSize
import FH.R22_Clips
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def edge (Q R : Box) (j : ℕ) (δ : ℝ) :=
  (struck Q R j).filter fun i =>
    ∃ o, |corner j i o-bottom Q R o| ≤ 5*δ ∨ |corner j i o-top Q R o| ≤ 5*δ

theorem edge_mem :
    i ∈ edge Q R j δ ↔ i ∈ struck Q R j ∧
      ∃ o, |corner j i o-bottom Q R o| ≤ 5*δ ∨ |corner j i o-top Q R o| ≤ 5*δ :=
  Finset.mem_filter

theorem edge_card (Q R : Box) (h : 0 < δ) (s : 1 ≤ δ*2^j) :
    ((edge Q R j δ).card:ℝ) ≤ 66*δ*(2^j)^3 := by
  let f (o) := strip j (bottom Q R o) δ o ∪ strip j (top Q R o) δ o
  have m : edge Q R j δ ⊆ Finset.univ.biUnion f := by
    intro i a
    obtain ⟨w,o,u⟩ := edge_mem.mp a
    have z := (hit_iff.mp w).1
    refine Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
    exact u.imp (fun b => strip_mem.mpr ⟨z,b⟩) (fun b => strip_mem.mpr ⟨z,b⟩)
  have b (o d) : ((strip j d δ o).card : ℝ) ≤ 11*δ*(2^j)^3 := by
    have x := Nat.cast_le (α:=ℝ) |>.mpr (strip_card o j d δ)
    push_cast at x
    exact x.trans ((mul_le_mul_of_nonneg_right (lane_len h s d) (by positivity)).trans_eq (by ring))
  have c (o) : ((f o).card:ℝ) ≤ 22*δ*(2^j)^3 := by
    have p := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le (strip j (bottom Q R o) δ o) (strip j (top Q R o) δ o))
    rw [Nat.cast_add] at p
    exact p.trans ((add_le_add (b _ _) (b _ _)).trans_eq (by ring))
  have z := Nat.cast_le (α:=ℝ) |>.mpr ((Finset.card_le_card m).trans Finset.card_biUnion_le)
  rw [Nat.cast_sum] at z
  exact z.trans ((Finset.sum_le_sum fun o _ => c o).trans_eq (by simp;ring))

#print axioms edge_card
end FH.R22
