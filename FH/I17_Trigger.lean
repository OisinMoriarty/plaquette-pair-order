/- Summing the frozen-volume charges over a disjoint family does not double-count any event. -/
import FH.I17_Affected
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr

def Trigger (n : ℕ) (W : Wit) (fl : FreeList) (Q : Box) : Prop :=
  ∀ i, point (fl.2.1 i,fl.2.2 i) ∈ region Q → i ∈ affected W n fl

def score (n : ℕ) (W : Wit) (fl : FreeList) (Q : Box) :=
  if Trigger n W fl Q then Q.vol else 0

theorem score_nn (n : ℕ) (W : Wit) (fl : FreeList) (Q : Box) :
    0 ≤ score n W fl Q := by
  unfold score
  split
  · exact volume_nn Q
  exact le_rfl

def spend (n : ℕ) (W : Wit) (fl : FreeList) (Q : Box) :=
  if Trigger n W fl Q then count Q fl else 0

theorem paid_pair (Y : Fixd) (n : ℕ) (W : Wit) (fl : FreeList) (Q : Box) :
    Y.pst/16 * score n W fl Q ≤ bonus Y Q fl + penalty Y Y.pst * spend n W fl Q := by
  unfold spend score bonus earn
  split_ifs
  · linarith only [le_max_right (0:ℝ) (Y.pst / 16 * Q.vol - penalty Y Y.pst * count Q fl)]
  simp

theorem spend_sum (h : (I : Set ι).PairwiseDisjoint fun i => region (B i)) :
    ∑ i ∈ I, spend n W fl (B i) ≤ (affected W n fl).card := by
  let T := I.filter fun i => Trigger n W fl (B i)
  have eq : ∑ i ∈ I, spend n W fl (B i) = ∑ i ∈ T, count (B i) fl := by
    simp only [T,Finset.sum_filter,spend]
  let U (i : ι) := Finset.univ.filter fun j : Fin fl.1 =>
    point (fl.2.1 j,fl.2.2 j) ∈ region (B i)
  have hs : T.biUnion U ⊆ affected W n fl := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hij).2
  have hd : (T : Set ι).PairwiseDisjoint U := by
    intro i hi j hj ne
    refine Finset.disjoint_left.mpr fun k hk h' => ?_
    exact Set.disjoint_left.mp (h (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 ne)
      (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp h').2
  have he (i : ι) : count (B i) fl = (U i).card := by
    rw [count,number_sum]
    simp only [U,hit,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [eq,Finset.sum_congr rfl fun i _ => he i,← Nat.cast_sum,← Finset.card_biUnion hd]
  exact Nat.cast_le.mpr (Finset.card_le_card hs)

def possible (W : Wit) (n : ℕ) (fl : FreeList) :=
  2400*(n:ℝ)^15 * (nFull W.Q W.G + ((nPins fl:ℝ) + (extras n fl).card))

theorem score_sum (h : (I : Set ι).PairwiseDisjoint fun i => region (B i))
    (hn : 0 < n) (Y : Fixd) (W : Wit) (fl : FreeList) :
    Y.pst/16 * ∑ i ∈ I, score n W fl (B i) ≤
      collect Y I B fl + penalty Y Y.pst * possible W n fl := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => paid_pair Y n W fl (B i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((spend_sum h).trans ?_) (penalty_pos ..).le)
  unfold possible
  exact_mod_cast (affected_card (W:=W) (fl:=fl) hn)

#print axioms score_sum
end FH.I17
