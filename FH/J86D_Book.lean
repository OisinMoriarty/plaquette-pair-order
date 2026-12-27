/-
Shared summation interface for H.12 and H.13 at one point.
Distinct labels can have exactly the same cells.
The time distance uses a periodic residue even at the seam.
-/
import FH.HY_H13c
noncomputable section
namespace FH.J86
open FH.HI

abbrev Cell (L J : ℕ) := HI.Site L × Fin J

def tdist {J : ℕ} (s t : Fin J) : ℕ :=
  (rep J ((s.val : ZMod J) - (t.val : ZMod J))).natAbs

/-- An upper radius may be used in place of the diameter.
The distinguished cell specifies where to charge a free label. -/
structure Book (L J : ℕ) (α : Type*) where
  X : α → Finset (Cell L J)
  center : α → Cell L J
  mem : ∀ a, center a ∈ X a
  r : α → ℕ
  space : ∀ a, ∀ x ∈ X a, ∀ y ∈ X a, dinf (x.1 - y.1) ≤ r a
  time : ∀ a, ∀ x ∈ X a, ∀ y ∈ X a, tdist x.2 y.2 ≤ r a
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a

variable {L J : ℕ} {α : Type*}

theorem timeBall (t : Fin J) (m : ℕ) :
    (Finset.univ.filter fun s : Fin J => tdist s t ≤ m).card ≤ 2 * m + 1 := by
  haveI : NeZero J := ⟨by have := t.isLt; omega⟩
  refine le_trans ?_ (HX.card_le_rep (L := J) m)
  refine Finset.card_le_card_of_injOn (fun s : Fin J => (s.val : ZMod J) - t.val)
    (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩) ?_
  intro s _ u _ h
  have he := congrArg ZMod.val (sub_left_injective h)
  rw [ZMod.val_natCast_of_lt s.isLt, ZMod.val_natCast_of_lt u.isLt] at he
  exact Fin.ext he

theorem siteBall [NeZero L] (x : HI.Site L) (m : ℕ) :
    (Finset.univ.filter fun y : HI.Site L => dinf (y - x) ≤ m).card ≤ (2 * m + 1)^2 := by
  refine le_trans ?_ (HY.card_dinf (L := L) m)
  exact Finset.card_le_card_of_injOn (fun y => y - x)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h => sub_left_injective h)

theorem cardSite [NeZero L] : (Fintype.card (HI.Site L) : ℝ) = Nn L := by
  rw [Fintype.card_prod, ZMod.card]
  unfold Nn
  push_cast
  ring

theorem cardLink [NeZero L] : (Fintype.card (Link L) : ℝ) = 2 * Nn L := by
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, cardSite]
  push_cast
  ring

theorem cardCell [NeZero L] : (Fintype.card (Cell L J) : ℝ) = Nn L * J := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, cardSite]

namespace Book
variable (B : Book L J α)

def w (a : α) : ℝ := 1 + (B.r a : ℝ)

theorem one_le (a : α) : 1 ≤ B.w a := le_add_of_nonneg_right (Nat.cast_nonneg _)
theorem w_nonneg (a : α) : 0 ≤ B.w a := zero_le_one.trans (B.one_le a)

theorem dist_le (a : α) (x : Cell L J) (hx : x ∈ B.X a)
    (y : Cell L J) (hy : y ∈ B.X a) : (dinf (x.1 - y.1) : ℝ) ≤ B.w a :=
  (Nat.cast_le.mpr (B.space a x hx y hy)).trans (le_add_of_nonneg_left zero_le_one)

theorem card_nat [NeZero L] (a : α) : (B.X a).card ≤ (2 * B.r a + 1)^3 := by
  let z := B.center a
  let U := Finset.univ.filter fun y : HI.Site L => dinf (y - z.1) ≤ B.r a
  let V := Finset.univ.filter fun s : Fin J => tdist s z.2 ≤ B.r a
  have hs : B.X a ⊆ U ×ˢ V := by
    intro y hy
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.space a y hy z (B.mem a)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.time a y hy z (B.mem a)⟩⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_product, pow_succ]
  exact Nat.mul_le_mul (siteBall z.1 _) (timeBall z.2 _)

theorem card [NeZero L] (a : α) : ((B.X a).card : ℝ) ≤ 8 * B.w a ^ 3 := by
  refine (Nat.cast_le.mpr (B.card_nat a)).trans ?_
  push_cast
  have h : 2 * (B.r a : ℝ) + 1 ≤ 2 * B.w a := by unfold w; linarith
  exact (pow_le_pow_left₀ (by positivity) h 3).trans (le_of_eq (by ring))

/-- Weighted local incidence estimate on arbitrary finite subfamilies,
including repetitions of one support under distinct labels. -/
def H8 (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (z : Cell L J) (s : Finset α),
    (∑ a ∈ s, if z ∈ B.X a then B.w a ^ k * B.mass a else 0) ≤ δ

variable {B} {k m : ℕ} {δ : ℝ}

theorem H8.mono (h : B.H8 k δ) (hm : m ≤ k) : B.H8 m δ := by
  intro z s
  refine le_trans (Finset.sum_le_sum ?_) (h z s)
  intro a _
  split
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (B.one_le a) hm) (B.nonneg a)
  · exact le_rfl

theorem H8.on (h : B.H8 k δ) (z : Cell L J) (s : Finset α)
    (hs : ∀ a ∈ s, z ∈ B.X a) : ∑ a ∈ s, B.w a ^ k * B.mass a ≤ δ := by
  refine le_trans (Finset.sum_le_sum ?_) (h z s)
  intro a ha
  rw [if_pos (hs a ha)]

theorem H8.total [NeZero L] (h : B.H8 k δ) (s : Finset α) :
    ∑ a ∈ s, B.w a ^ k * B.mass a ≤ δ * (Nn L * J) := by
  calc
    _ ≤ ∑ a ∈ s, ∑ z : Cell L J,
        if z ∈ B.X a then B.w a ^ k * B.mass a else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hn : 0 ≤ B.w a ^ k * B.mass a :=
        mul_nonneg (pow_nonneg (B.w_nonneg a) _) (B.nonneg a)
      exact (if_pos (B.mem a) : (if B.center a ∈ B.X a then B.w a ^ k * B.mass a
        else 0) = _).symm.le.trans
        (Finset.single_le_sum (f := fun z => if z ∈ B.X a then B.w a ^ k * B.mass a else 0)
          (fun _ _ => by dsimp only; split <;> first | exact hn | exact le_rfl) (Finset.mem_univ _))
    _ ≤ ∑ _z : Cell L J, δ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => h z s
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardCell, mul_comm]

theorem H8.summable [NeZero L] (h : B.H8 k δ) :
    Summable (fun a => B.w a ^ k * B.mass a) :=
  summable_of_sum_le (fun a => mul_nonneg (pow_nonneg (B.w_nonneg a) k) (B.nonneg a)) h.total

theorem H8.tsum [NeZero L] (h : B.H8 k δ) :
    ∑' a, B.w a ^ k * B.mass a ≤ δ * (Nn L * J) :=
  h.summable.tsum_le_of_sum_le h.total

end Book

/-- H.8(a) after all other inputs of one leg have been fixed. Use this on
a representative for which the identity holds, or after averaging. -/
def ZeroLeg [NeZero L] {R : Type*} [AddCommMonoid R] (g : HI.Site L → R) : Prop :=
  ∑ x, g x = 0

namespace ZeroLeg
variable [NeZero L] {R : Type*} [Ring R] {g : HI.Site L → R}

theorem sub (h : ZeroLeg g) (f : HI.Site L → R) (c : R) :
    ∑ x, f x * g x = ∑ x, (f x - c) * g x := by
  unfold ZeroLeg at h
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

theorem sub_right (h : ZeroLeg g) (f : HI.Site L → R) (c : R) :
    ∑ x, g x * f x = ∑ x, g x * (f x - c) := by
  unfold ZeroLeg at h
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

theorem two {K : HI.Site L → HI.Site L → R}
    (hx : ∀ y, ZeroLeg (fun x => K x y)) (hy : ∀ x, ZeroLeg (K x))
    (f f' : HI.Site L → R) (c c' : R) :
    ∑ x, ∑ y, f x * K x y * f' y =
      ∑ x, ∑ y, (f x - c) * K x y * (f' y - c') := by
  have h : ZeroLeg (fun x => ∑ y, K x y * f' y) := by
    unfold ZeroLeg
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by
      rw [← Finset.sum_mul, show ∑ x, K x y = 0 from hx y, zero_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [h.sub f c]
  exact Finset.sum_congr rfl fun x _ => congrArg _ ((hy x).sub_right f' c')

end ZeroLeg
end FH.J86

#print axioms FH.J86.timeBall
#print axioms FH.J86.siteBall
#print axioms FH.J86.cardSite
#print axioms FH.J86.cardLink
#print axioms FH.J86.cardCell
#print axioms FH.J86.Book.one_le
#print axioms FH.J86.Book.w_nonneg
#print axioms FH.J86.Book.dist_le
#print axioms FH.J86.Book.card_nat
#print axioms FH.J86.Book.card
#print axioms FH.J86.Book.H8.mono
#print axioms FH.J86.Book.H8.on
#print axioms FH.J86.Book.H8.total
#print axioms FH.J86.Book.H8.summable
#print axioms FH.J86.Book.H8.tsum
#print axioms FH.J86.ZeroLeg.sub
#print axioms FH.J86.ZeroLeg.sub_right
#print axioms FH.J86.ZeroLeg.two
