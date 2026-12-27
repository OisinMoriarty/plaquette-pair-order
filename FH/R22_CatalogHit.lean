import FH.R22_Catalog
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
theorem Nested.ends (v : Nested Q R) (h : H22.Thick Q) (o) :
    low Q o ≤ low R o ∧ low R o + ext R o ≤ low Q o + 2*Q.s := by
  have p : ext Q o ≤ 2*Q.s := by
    fin_cases o
    · exact h.left.2.2
    · exact h.right.2.2
    · exact h.clock.2.2
  exact ⟨(v o).1,by linarith [side_diff R o,side_diff Q o,(v o).2]⟩

theorem contains {p : Pos} {k a b : ℕ} (hb : 0 < b) (h : H22.Thick Q)
    (e : Q.s = D) (z : Nested Q (brick p k a b hb)) :
    (p,k,a,b) ∈ allBoxes Q D := by
  subst D
  have u := z.ends h 0
  have v := z.ends h 1
  have w := z.ends h 2
  change (Q.x1:ℝ)-1/2 ≤ p.1-1/2 ∧ p.1-(1/2:ℝ)+k ≤ (Q.x1:ℝ)-1/2+2*Q.s at u
  change (Q.x2:ℝ)-1/2 ≤ p.2.1-1/2 ∧ p.2.1-(1/2:ℝ)+a ≤ (Q.x2:ℝ)-1/2+2*Q.s at v
  change Q.t0 ≤ (p.2.2:ℝ) ∧ (p.2.2:ℝ)+b ≤ Q.t0+2*Q.s at w
  have m : 2*Q.s+1 < side Q.s := (show 2*Q.s+1 < 3*Q.s by linarith [h.size]).trans_le (Nat.le_ceil _)
  simp only [allBoxes,Finset.mem_product,Finset.mem_range,grid_mem]
  have f := Int.floor_le Q.t0
  have y := Int.lt_floor_add_one Q.t0
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals
    first | rw [←Int.cast_le (R:=ℝ)] | rw [←Int.cast_lt (R:=ℝ)] | rw [←Nat.cast_lt (α:=ℝ)]
    push_cast
    linarith [show (0:ℝ) ≤ k by positivity,show (0:ℝ) ≤ a by positivity,
      show (0:ℝ) ≤ b by positivity]

#print axioms contains
end FH.R22
