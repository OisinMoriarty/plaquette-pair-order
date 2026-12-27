/-
H.13 item 6. Spatial displacements live in the actual finite group.
The time coordinate of a displacement entry is the cell in which the
other current is sampled. This coordinate is not summed a second time.
-/
import FH.J86D_Book
import FH.J86E_Columns

open FH.HI FH.J86
noncomputable section
namespace FH.J86D

abbrev Hit (L J : ℕ) := Link L × Fin J
abbrev Table (L J : ℕ) := Hit L J → J86.Cell L J → ℝ
variable {L J : ℕ} {α : Type*}

def origin (i : Hit L J) : J86.Cell L J := (i.1.1, i.2)

/-- Bijective even on the seam and at the half-period. -/
def shift (i : Hit L J) : Equiv.Perm (J86.Cell L J) :=
  Equiv.prodCongr (Equiv.addLeft i.1.1) (Equiv.refl (Fin J))

theorem shift_apply (i : Hit L J) (v : J86.Cell L J) :
    shift i v = (i.1.1 + v.1, v.2) := rfl

theorem shift_dist (i : Hit L J) (v : J86.Cell L J) :
    dinf ((shift i v).1 - (origin i).1) = dinf v.1 := by
  rw [shift_apply]
  simp [origin]

def weight (ξ : HI.Site L) : ℝ := 1 + (dinf ξ : ℝ)
theorem weight_pos (ξ : HI.Site L) : 0 < weight ξ := by unfold weight; positivity

/-- Charge each fixed leg label at most the whole mass. No disintegration
of a pathwise supremum into a sum of suprema is required. -/
def entry (B : Book L J α) (a : α) (i : Hit L J) (v : J86.Cell L J) : ℝ :=
  if origin i ∈ B.X a then (if shift i v ∈ B.X a then B.mass a else 0) else 0

def table (B : Book L J α) (s : Finset α) : Table L J :=
  fun i v => ∑ a ∈ s, entry B a i v

theorem entry_nonneg (B : Book L J α) (a : α) (i : Hit L J) (v : J86.Cell L J) :
    0 ≤ entry B a i v := by
  unfold entry
  exact ite_nonneg (ite_nonneg (B.nonneg a) le_rfl) le_rfl

theorem entry_le (B : Book L J α) (a : α) (i : Hit L J) (v : J86.Cell L J) :
    entry B a i v ≤ B.mass a := by
  unfold entry
  split_ifs <;> first | exact B.nonneg a | exact le_rfl

variable [NeZero L]

theorem cardHit : (Fintype.card (Hit L J) : ℝ) = 2 * Nn L * J := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, cardLink]

/-- First weighted moment, summed over all displacements and all cells of
the *other* current, at fixed oriented current and its own cell. -/
structure Rows (K : Table L J) (A : ℝ) : Prop where
  nn : ∀ i v, 0 ≤ K i v
  bound : ∀ i, ∑ v, K i v * weight v.1 ≤ A

theorem entry_row (B : Book L J α) (a : α) (i : Hit L J) :
    ∑ v, entry B a i v * weight v.1 ≤
      8 * (if origin i ∈ B.X a then B.w a ^ 4 * B.mass a else 0) := by
  by_cases ho : origin i ∈ B.X a
  · rw [if_pos ho]
    calc
      _ ≤ ∑ v : J86.Cell L J, if shift i v ∈ B.X a then B.mass a * B.w a else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold entry
        rw [if_pos ho]
        by_cases hv : shift i v ∈ B.X a
        · rw [if_pos hv, if_pos hv]
          apply mul_le_mul_of_nonneg_left _ (B.nonneg a)
          have hd := B.space a (shift i v) hv (origin i) ho
          rw [shift_dist] at hd
          exact add_le_add (le_refl (1 : ℝ)) (Nat.cast_le.mpr hd)
        · rw [if_neg hv, if_neg hv, zero_mul]
      _ = ∑ x : J86.Cell L J, if x ∈ B.X a then B.mass a * B.w a else 0 :=
        Fintype.sum_equiv (shift i) _ _ fun _ => rfl
      _ = ((B.X a).card : ℝ) * (B.mass a * B.w a) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * B.w a ^ 3) * (B.mass a * B.w a) :=
        mul_le_mul_of_nonneg_right (B.card a) (mul_nonneg (B.nonneg a) (B.w_nonneg a))
      _ = _ := by ring
  · simp [entry, ho]

theorem table_rows {B : Book L J α} {δ : ℝ} (h : B.H8 4 δ) (s : Finset α) :
    Rows (table B s) (8 * δ) := by
  constructor
  · exact fun i v => Finset.sum_nonneg fun a _ => entry_nonneg B a i v
  · intro i
    unfold table
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => entry_row B a i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h _ s) (by norm_num)

/-- Weighted Cauchy at fixed values of both time cells. -/
theorem weightedCS {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i * b i)^2 ≤ (∑ i, a i) * ∑ i, a i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (a i) * b i)
  have he (i : ι) : Real.sqrt (a i) * (Real.sqrt (a i) * b i) = a i * b i := by
    rw [← mul_assoc, Real.mul_self_sqrt (ha i)]
  simpa only [he, mul_pow, Real.sq_sqrt (ha _)] using h

/-- The column difference at the translated site, with the orientation
and the actual starting site retained. -/
def diff (f : Link L → HI.Site L → ℝ) (i j : Link L) (ξ : HI.Site L) : ℝ :=
  |f j (i.1 + ξ) - f j i.1|

def cost (K : Table L J) (f : Link L → HI.Site L → ℝ) (i j : Hit L J) : ℝ :=
  ∑ ξ : HI.Site L, K i (ξ, j.2) * diff f i.1 j.1 ξ

variable {K K' : Table L J} {A A' C : ℝ} {f : Link L → HI.Site L → ℝ}

theorem Rows.cost_nn (h : Rows K A) (f : Link L → HI.Site L → ℝ) (i j : Hit L J) :
    0 ≤ cost K f i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (h.nn _ _) (abs_nonneg _)

theorem normalized_diff (hf : Columns f C) (i : Link L) (ξ : HI.Site L) :
    ∑ j : Link L, (diff f i j ξ / weight ξ) ^ 2 ≤ C ^ 2 := by
  simp only [div_pow, ← Finset.sum_div, diff, sq_abs]
  rw [div_le_iff₀ (pow_pos (weight_pos ξ) 2)]
  refine (hf _ _).trans ?_
  rw [add_sub_cancel_left, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg C)

theorem Rows.slice (h : Rows K A) (i : Hit L J) (t : Fin J) :
    ∑ ξ, K i (ξ,t) * weight ξ ≤ A := by
  have hh := h.bound i
  rw [Fintype.sum_prod_type_right] at hh
  refine le_trans ?_ hh
  exact Finset.single_le_sum (f := fun s : Fin J => ∑ ξ, K i (ξ,s) * weight ξ)
    (fun _ _ => Finset.sum_nonneg fun ξ _ => mul_nonneg (h.nn _ _) (weight_pos ξ).le)
    (Finset.mem_univ t)

theorem Rows.one_column (h : Rows K A) (f : Link L → HI.Site L → ℝ) (i j : Hit L J) :
    cost K f i j ^ 2 ≤ A * ∑ ξ, (K i (ξ,j.2) * weight ξ) *
      (diff f i.1 j.1 ξ / weight ξ)^2 := by
  have hn (ξ : HI.Site L) := mul_nonneg (h.nn i (ξ,j.2)) (weight_pos ξ).le
  have he (ξ : HI.Site L) : K i (ξ,j.2) * weight ξ * (diff f i.1 j.1 ξ / weight ξ) =
      K i (ξ,j.2) * diff f i.1 j.1 ξ := by
    rw [mul_assoc, mul_div_cancel₀ _ (weight_pos ξ).ne']
  have e := weightedCS (fun ξ => K i (ξ,j.2) * weight ξ)
    (fun ξ => diff f i.1 j.1 ξ / weight ξ) hn
  simp only [he] at e
  exact e.trans (mul_le_mul_of_nonneg_right (h.slice i j.2)
    (Finset.sum_nonneg fun ξ _ => mul_nonneg (hn ξ) (sq_nonneg _)))

/-- The full displacement sum. The sum over the second time is paid
*inside* the local first moment. Only the sum over j's two orientations
and sites is handled by H.11. -/
theorem Rows.cost_sq (h : Rows K A) (hA : 0 ≤ A) (hf : Columns f C) (i : Hit L J) :
    ∑ j, cost K f i j ^ 2 ≤ (A * C) ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => h.one_column f i j).trans ?_
  rw [← Finset.mul_sum, mul_pow, sq A, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have hh := mul_le_mul_of_nonneg_right (h.bound i) (sq_nonneg C)
  refine le_trans ?_ hh
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ξ _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (normalized_diff hf i.1 ξ)
    (mul_nonneg (h.nn _ _) (weight_pos _).le)

/-- Fixed-displacement clause of the manuscript, including the factor
two for positive link orientations. -/
theorem fixed (hf : Columns f C) (hC : 0 ≤ C) (ξ ξ' : HI.Site L) :
    ∑ i : Link L, ∑ j : Link L, diff f i j ξ * diff f j i ξ' ≤
      2 * Nn L * ((C * dinf ξ) * (C * dinf ξ')) := by
  rw [← cardLink]
  exact HY.item6 (fun i j : Link L => f j (i.1 + ξ) - f j i.1)
    (fun i j : Link L => f i (j.1 + ξ') - f i j.1) (by positivity) (by positivity)
    (fun i => by simpa only [add_sub_cancel_left] using hf (i.1 + ξ) i.1)
    (fun j => by simpa only [add_sub_cancel_left] using hf (j.1 + ξ') j.1)

/-- Each entry uses the other leg's cell and its own starting vertex.
The two time indices are interchanged, not summed independently. -/
def crossed (K K' : Table L J) (f : Link L → HI.Site L → ℝ) : ℝ :=
  ∑ i : Hit L J, ∑ j : Hit L J, cost K f i j * cost K' f j i

theorem Rows.cross (h : Rows K A) (h' : Rows K' A') (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hf : Columns f C) (hC : 0 ≤ C) :
    crossed K K' f ≤ 2 * Nn L * J * ((A * C) * (A' * C)) := by
  have e := HY.item6 (cost K f) (fun i j => cost K' f j i)
    (mul_nonneg hA hC) (mul_nonneg hA' hC) (h.cost_sq hA hf) (h'.cost_sq hA' hf)
  simpa only [abs_of_nonneg (h.cost_nn _ _ _), abs_of_nonneg (h'.cost_nn _ _ _),
    cardHit, crossed] using e

/-- Item 6 as a nonnegative majorant for two arbitrary finite selections.
Both supports may be repeated with independent labels. -/
theorem finite_cross {B : Book L J α} {δ : ℝ} (h : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (s t : Finset α) :
    crossed (table B s) (table B t) f ≤ 128 * C ^ 2 * δ ^ 2 * (Nn L * J) := by
  exact ((table_rows h s).cross (table_rows h t) (by positivity) (by positivity) hf hC).trans
    (le_of_eq (by ring))

/-- Uniform coefficient fixed from H.11 before the labels, number of cells,
R₀, δ, volume or momentum. The time comparison J ≤ Uβ supplies exactly
one microscopic factor, e.g. U = τ⁻¹ in exchange units. -/
theorem finite_H11 {ℓ : ℝ × ℝ → ℝ} (h : H_11 ℓ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ f : Link L → HI.Site L → ℝ,
        Q84M.PartOf ℓ p u f → ∀ (J : ℕ) (β δ : ℝ), (J : ℝ) ≤ U * β → 0 ≤ δ →
          ∀ {α : Type*} (B : Book L J α), B.H8 4 δ → ∀ s t : Finset α,
            crossed (table B s) (table B t) f ≤ D * δ ^ 2 * (Nn L * β) := by
  obtain ⟨C, hC, hc⟩ := columns_of_H11 h
  refine ⟨128 * C ^ 2 * U, by positivity, ?_⟩
  intro L nz ev p u hu f hf J β δ hJ hδ α B hb s t
  refine (finite_cross hb hδ (hc L ev p u hu f hf) hC s t).trans ?_
  have hn : 0 ≤ Nn L := by unfold Nn; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hn)
    (by positivity : 0 ≤ 128 * C ^ 2 * δ ^ 2)).trans (le_of_eq (by ring))

end FH.J86D

#print axioms FH.J86D.shift_apply
#print axioms FH.J86D.shift_dist
#print axioms FH.J86D.weight_pos
#print axioms FH.J86D.entry_nonneg
#print axioms FH.J86D.entry_le
#print axioms FH.J86D.cardHit
#print axioms FH.J86D.entry_row
#print axioms FH.J86D.table_rows
#print axioms FH.J86D.weightedCS
#print axioms FH.J86D.Rows.cost_nn
#print axioms FH.J86D.normalized_diff
#print axioms FH.J86D.Rows.slice
#print axioms FH.J86D.Rows.one_column
#print axioms FH.J86D.Rows.cost_sq
#print axioms FH.J86D.fixed
#print axioms FH.J86D.Rows.cross
#print axioms FH.J86D.finite_cross
#print axioms FH.J86D.finite_H11
