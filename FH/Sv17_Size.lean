/-
FH.Sv17_Size. Bound the strip cardinality using actual dyadic rounding. Floors of the end times need not stay away from integers.
-/
import FH.Sv17_Near
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

theorem interval {a b : ℤ} {r : ℝ} (hr : 0 ≤ r) (h : (b : ℝ) + 1 - a ≤ r) :
    ((Finset.Icc a b).card : ℝ) ≤ r := by
  rw [Int.card_Icc]
  by_cases g : 0 ≤ b+1-a
  · rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg g]
    push_cast
    exact h
  simpa [Int.toNat_eq_zero.mpr (le_of_not_ge g)] using hr

theorem normal (x : ℤ) : ((norm x).card:ℝ) ≤ 3 :=
  interval (by norm_num) (by push_cast; linarith)

theorem clock_card (ht : 256 ≤ T.width R) (hc : R.IsCube) :
    ((clock R T).card : ℝ) ≤ 2*T.width R := by
  apply interval (by linarith)
  have t : tplane R T.j (T.k2 + 1) - tplane R T.j T.k2 = T.width R := by
    simp only [tplane,hc.2.2.2,Tile.width,Nat.cast_add,Nat.cast_one]
    ring
  linarith only [ht,t,Int.lt_floor_add_one (tplane R T.j T.k2),
    Int.floor_le (tplane R T.j (T.k2 + 1))]

theorem fringe_card (ht : 256 ≤ T.width R) (hk : T.k1 < 2 ^ T.j)
    (o : ℤ) (up : Bool) (x : ℤ) (L : ℕ) (e : (b₀:ℤ) ∣ x-o) (f : b₀ ∣ L)
    (h : |(L:ℝ)-R.s| ≤ b₀/2) :
    ((fringe o up x L T).card : ℝ) ≤ 4*T.width R := by
  apply interval (by linarith)
  have t := (abs_lt.mp (FH.Fin.tile_width o up x L e f R.s _ h _ _ hk)).2
  have v : (b₀:ℝ)/2/2^T.j ≤ 128 := by
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    norm_num [b₀]
  unfold Tile.width at *
  push_cast at *
  linarith only [ht,t,v]

theorem strip_card (ht : 256 ≤ T.width R) (hk : T.k1 < 2 ^ T.j) (hc : R.IsCube) :
    ((strip R T).card : ℝ) ≤ 24 * (T.width R)^2 := by
  have h₁ := fringe_card ht hk R.ph.o.1 R.ph.up1 R.x1 R.L1 hc.1.1 hc.1.2.2.1 hc.2.2.1
  have h₂ := fringe_card ht hk R.ph.o.2 R.ph.up2 R.x2 R.L2 hc.1.2.1 hc.1.2.2.2
    (by rw [← hc.2.1];exact hc.2.2.1)
  have h := clock_card ht hc
  have e (x : ℤ) := mul_le_mul_of_nonneg_right (normal x)
    (Nat.cast_nonneg (α:=ℝ) (fringe R.ph.o.2 R.ph.up2 R.x2 R.L2 T).card)
  have g (x : ℤ) := mul_le_mul_of_nonneg_left (normal x)
    (Nat.cast_nonneg (α:=ℝ) (fringe R.ph.o.1 R.ph.up1 R.x1 R.L1 T).card)
  have p (x : ℤ) := (mul_le_mul_of_nonneg_right (e x)
    (Nat.cast_nonneg (α:=ℝ) (clock R T).card)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 3))
      h (by positivity) (by linarith))
  have q (x : ℤ) := (mul_le_mul_of_nonneg_right (g x)
    (Nat.cast_nonneg (α:=ℝ) (clock R T).card)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 3))
      h (by positivity) (by linarith))
  cases e : T.f <;> simp only [strip,e,Finset.card_product,Nat.cast_mul,
    Finset.card_empty,Nat.cast_zero]
  · exact (p _).trans_eq (by ring)
  · exact (p _).trans_eq (by ring)
  · exact (q _).trans_eq (by ring)
  · exact (q _).trans_eq (by ring)
  · positivity
  · positivity

#print axioms strip_card
end FH.Sv17
