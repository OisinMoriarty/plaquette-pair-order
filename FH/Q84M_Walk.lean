/- Telescoping in the two periodic coordinates for the first (H18) bound. -/
import FH.Q84M_Sup

open FH.HI FH.HR
noncomputable section
namespace FH.Q84M
variable {L : ℕ} [NeZero L] {Q : HR.Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
    {k : ℕ} {f : Link L → HI.Site L → ℝ} {B : ℝ}

private theorem walk_nat
    (hstep : ∀ x j, XBound Q F k (fun i => f i x - f i (x + e1 L j)) B)
    (j : Bool) (x : HI.Site L) (n : ℕ) :
    XBound Q F k (fun i => f i x - f i (x + n • e1 L j)) (n * B) := by
  have hs := XBound.sum (Finset.range n)
    (fun m i => f i (x + m • e1 L j) - f i (x + m • e1 L j + e1 L j))
    (fun _ => B) (fun m _ => hstep (x + m • e1 L j) j)
  have he : ∀ i, (∑ m ∈ Finset.range n,
      (f i (x + m • e1 L j) - f i (x + m • e1 L j + e1 L j))) =
      f i x - f i (x + n • e1 L j) := by
    intro i
    simpa only [succ_nsmul, ← add_assoc, zero_smul, add_zero] using
      Finset.sum_range_sub' (fun m => f i (x + m • e1 L j)) n
  simp only [he] at hs
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs

private theorem walk_int
    (hstep : ∀ x j, XBound Q F k (fun i => f i x - f i (x + e1 L j)) B)
    (j : Bool) (x : HI.Site L) (z : ℤ) :
    XBound Q F k (fun i => f i x - f i (x + z • e1 L j)) (z.natAbs * B) := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, natCast_zsmul]
    simpa using walk_nat hstep j x z.natAbs
  · have h' := (walk_nat hstep j (x + z • e1 L j) z.natAbs).neg
    have he : x + z • e1 L j + z.natAbs • e1 L j = x := by
      rw [← natCast_zsmul, add_assoc, ← add_smul, show z + (z.natAbs : ℤ) = 0 by omega,
        zero_smul, add_zero]
    simpa only [he, neg_sub] using h'

/-- A path from y to x with at most 2 dinf(x-y) signed steps.
In particular the result also covers x = y and a seam at a half period. -/
theorem walk_X (hB : 0 ≤ B)
    (hstep : ∀ x j, XBound Q F k (fun i => f i x - f i (x + e1 L j)) B)
    (x y : HI.Site L) :
    XBound Q F k (fun i => f i x - f i y) (2 * B * dinf (x - y)) := by
  let z := x - y
  let w := y + rep L z.1 • e1 L false
  have hex : w + rep L z.2 • e1 L true = x := by
    have h1 := rep_cast z.1
    have h2 := rep_cast z.2
    have he : (rep L z.1 • e1 L false + rep L z.2 • e1 L true : HI.Site L) = z := by
      unfold e1
      ext <;> simp [h1, h2]
    unfold w
    rw [add_assoc, he]
    simp [z]
  have ha := walk_int hstep false y (rep L z.1)
  have hb := walk_int hstep true w (rep L z.2)
  rw [hex] at hb
  have h := (ha.add hb).neg
  change XBound Q F k (fun i => -((f i y - f i w) + (f i w - f i x))) _ at h
  simp only [sub_add_sub_cancel, neg_sub] at h
  refine h.mono ?_
  have d1 : ((rep L z.1).natAbs : ℝ) ≤ dinf z := Nat.cast_le.mpr (le_max_left _ _)
  have d2 : ((rep L z.2).natAbs : ℝ) ≤ dinf z := Nat.cast_le.mpr (le_max_right _ _)
  refine (add_le_add (mul_le_mul_of_nonneg_right d1 hB)
    (mul_le_mul_of_nonneg_right d2 hB)).trans ?_
  exact le_of_eq (by unfold z; ring)

end FH.Q84M
#print axioms FH.Q84M.walk_X
