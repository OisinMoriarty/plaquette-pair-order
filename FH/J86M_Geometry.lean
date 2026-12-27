/-
H.13, geometric sums for items 2–4, 9–10. X is an actual set of
spacetime cells, and each possible current label has two orientations.
The book may assign identical sets to different labels.
-/
import FH.J86D_Book

open FH.HI
noncomputable section
namespace FH.J86M

abbrev Bond (L J : ℕ) := J86.Cell L J × Bool
abbrev VV (L J : ℕ) := J86.Cell L J × J86.Cell L J
abbrev AV (L J : ℕ) := Bond L J × J86.Cell L J
abbrev AVV (L J : ℕ) := Bond L J × VV L J

variable {L J : ℕ} {α : Type*}

def idx (i : Bond L J) : Link L × Fin J := ((i.1.1, i.2), i.1.2)

/-- Cells with one of the two positive bond labels at their first site. -/
def bonds (X : Finset (J86.Cell L J)) : Finset (Bond L J) :=
  X ×ˢ (Finset.univ : Finset Bool)

def vvLabels (X : Finset (J86.Cell L J)) : Finset (VV L J) := X ×ˢ X

def avLabels (X : Finset (J86.Cell L J)) : Finset (AV L J) := bonds X ×ˢ X

def avvLabels (X : Finset (J86.Cell L J)) : Finset (AVV L J) :=
  bonds X ×ˢ vvLabels X

variable [NeZero L] (B : J86.Book L J α)

theorem card_bonds (a : α) : ((bonds (B.X a)).card : ℝ) ≤ 16 * B.w a ^ 3 := by
  rw [bonds, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  push_cast
  linarith [B.card a]

theorem card_vv (a : α) : ((vvLabels (B.X a)).card : ℝ) ≤ 64 * B.w a ^ 6 := by
  rw [vvLabels, Finset.card_product, Nat.cast_mul, ← pow_two]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (B.card a) 2).trans (le_of_eq (by ring))

theorem card_av (a : α) : ((avLabels (B.X a)).card : ℝ) ≤ 128 * B.w a ^ 6 := by
  rw [avLabels, Finset.card_product, Nat.cast_mul]
  have h := B.w_nonneg a
  exact (mul_le_mul (card_bonds B a) (B.card a) (Nat.cast_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

theorem card_avv (a : α) : ((avvLabels (B.X a)).card : ℝ) ≤ 1024 * B.w a ^ 9 := by
  rw [avvLabels, Finset.card_product, Nat.cast_mul]
  have h := B.w_nonneg a
  exact (mul_le_mul (card_bonds B a) (card_vv B a) (Nat.cast_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

theorem index_sum (S : Link L × Fin J → ℝ) :
    ∑ i : Bond L J, S (idx i) ^ 2 = ∑ z, S z ^ 2 := by
  let e : Bond L J ≃ Link L × Fin J :=
    ⟨idx, fun z => ((z.1.1, z.2), z.1.2), fun _ => rfl, fun _ => rfl⟩
  exact Equiv.sum_comp e (fun z => S z ^ 2)

variable {B} {δ K C F : ℝ}

theorem energy_sum (h : B.H8 3 δ) (s : Finset α) (S : Link L × Fin J → ℝ) :
    ∑ a ∈ s, (B.w a ^ 3 * B.mass a) * ∑ i ∈ bonds (B.X a), S (idx i) ^ 2
      ≤ δ * ∑ z, S z ^ 2 := by
  have expand (a : α) : (∑ i ∈ bonds (B.X a), S (idx i) ^ 2) =
      ∑ i : Bond L J, if i.1 ∈ B.X a then S (idx i) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun i : Bond L J => i.1 ∈ B.X a) = bonds (B.X a) := by
      ext i
      simp [bonds]
    rw [he]
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.mul_sum, ← index_sum S, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = (∑ a ∈ s, if i.1 ∈ B.X a then B.w a ^ 3 * B.mass a else 0) * S (idx i) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by split <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h i.1 s) (sq_nonneg _)

/-- Uniform deterministic price per site/cell pair and fixed label. -/
def vvCost (B : J86.Book L J α) (K C : ℝ) (a : α) : ℝ :=
  (K * B.mass a) * ((C * B.w a) * (C * B.w a))

def avCost (B : J86.Book L J α) (K C : ℝ) (S : Link L × Fin J → ℝ)
    (a : α) (i : AV L J) : ℝ :=
  (K * B.mass a) * (S (idx i.1) ^ 2 + (C * B.w a) ^ 2)

def avvCost (B : J86.Book L J α) (K F C : ℝ) (a : α) : ℝ :=
  (F * (K * B.mass a)) * (1 * (C * B.w a))

theorem vv_cost (h : B.H8 8 δ) (s : Finset α) (hK : 0 ≤ K) (C : ℝ) :
    (∑ a ∈ s, ∑ _ ∈ vvLabels (B.X a), vvCost B K C a) ≤
      64 * K * C^2 * δ * (Nn L * J) := by
  calc
    _ ≤ ∑ a ∈ s, (64 * K * C^2) * (B.w a ^ 8 * B.mass a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm : 0 ≤ vvCost B K C a :=
        mul_nonneg (mul_nonneg hK (B.nonneg a)) (mul_self_nonneg _)
      refine (mul_le_mul_of_nonneg_right (card_vv B a) hm).trans ?_
      exact le_of_eq (by unfold vvCost; ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc (64 * K * C^2) δ]
      exact mul_le_mul_of_nonneg_left (h.total s) (by positivity)

theorem avv_cost (h : B.H8 10 δ) (s : Finset α) (hK : 0 ≤ K)
    (hF : 0 ≤ F) (hC : 0 ≤ C) :
    (∑ a ∈ s, ∑ _ ∈ avvLabels (B.X a), avvCost B K F C a) ≤
      1024 * K * F * C * δ * (Nn L * J) := by
  calc
    _ ≤ ∑ a ∈ s, (1024 * K * F * C) * (B.w a ^ 10 * B.mass a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm : 0 ≤ avvCost B K F C a := by
        have hw := B.w_nonneg a
        have ha := B.nonneg a
        unfold avvCost
        positivity
      refine (mul_le_mul_of_nonneg_right (card_avv B a) hm).trans ?_
      exact le_of_eq (by unfold avvCost; ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc (1024 * K * F * C) δ]
      exact mul_le_mul_of_nonneg_left (h.total s) (by positivity)

theorem av_cost (h : B.H8 8 δ) (s : Finset α) (hK : 0 ≤ K) (C : ℝ)
    (S : Link L × Fin J → ℝ) :
    (∑ a ∈ s, ∑ i ∈ avLabels (B.X a), avCost B K C S a i) ≤
      128 * K * C^2 * δ * (Nn L * J) + 8 * K * δ * ∑ z, S z ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s, ((128 * K * C^2) * (B.w a ^ 8 * B.mass a) +
        8 * K * ((B.w a ^ 3 * B.mass a) * ∑ i ∈ bonds (B.X a), S (idx i) ^ 2)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [avCost, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (card_av B a)
          (mul_nonneg (mul_nonneg hK (B.nonneg a)) (sq_nonneg _))).trans ?_
        exact le_of_eq (by ring)
      · rw [avLabels, Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hm : 0 ≤ K * B.mass a * ∑ i ∈ bonds (B.X a), S (idx i) ^ 2 :=
          mul_nonneg (mul_nonneg hK (B.nonneg a)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine (mul_le_mul_of_nonneg_right (B.card a) hm).trans ?_
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        mul_assoc (128 * K * C^2) δ, mul_assoc (8 * K) δ]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.total s) (by positivity))
        (mul_le_mul_of_nonneg_left (energy_sum (h.mono (by norm_num)) s S) (by positivity))

end FH.J86M
#print axioms FH.J86M.card_bonds
#print axioms FH.J86M.card_vv
#print axioms FH.J86M.card_av
#print axioms FH.J86M.card_avv
#print axioms FH.J86M.index_sum
#print axioms FH.J86M.energy_sum
#print axioms FH.J86M.vv_cost
#print axioms FH.J86M.avv_cost
#print axioms FH.J86M.av_cost
