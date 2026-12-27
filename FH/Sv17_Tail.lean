/-
FH.Sv17_Tail. Exact geometric summation of short levels. No logarithmic loss in the number of scales.
-/
import FH.Sv17_Scarce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

def tail (n : ℕ) (s v : ℝ) :=
  ∑ j ∈ Finset.range n, if s / 2 ^ j ≤ v then s / 2 ^ j else 0

theorem tail_bound (n : ℕ) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) :
    tail n s v ≤ 2*s ∧ tail n s v ≤ 2*v := by
  induction n generalizing s with
  | zero => simpa [tail] using And.intro hs hv
  | succ n ih =>
    have t := ih (s:=s/2) (by positivity)
    have e : tail (n+1) s v = tail n (s/2) v + if s ≤ v then s else 0 := by
      unfold tail
      rw [Finset.sum_range_succ']
      simp only [pow_zero,div_one,pow_succ',div_div]
    rw [e]
    split
    · constructor <;> linarith
    · constructor <;> linarith

theorem each_level {lam : Record} (hl : R.OnLattice)
    (hw : WellFormed R lam) (ha : lam.added = []) (j : ℕ) :
    ∑ T ∈ tilesAt j, (KP R lam T : ℝ) = (lam.acts.length : ℝ) := by
  exact_mod_cast sum_KP hl hw ha j

theorem tail_weight {lam : Record} (hl : R.OnLattice) (hs : 0 ≤ R.s)
    (hw : WellFormed R lam) (ha : lam.added = []) {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    (∑ T ∈ (allTiles m R).filter (fun T => T.width R ≤ v), T.width R * KP R lam T) ≤
      2 * v * lam.acts.length := by
  let n := lastLevel m R.s + 1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail_bound n hs hv).2 (Nat.cast_nonneg _))
  rw [Finset.sum_filter,sum_allTiles,tail,Finset.sum_mul]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← each_level hl hw ha j,Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Tile.width,(mem_tilesAt.mp hT).1]
  split <;> simp

#print axioms tail_weight
end FH.Sv17
