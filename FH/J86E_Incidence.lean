/-
Local masses for a single link leg and a pair of link legs.
Both endpoints and both orientations are counted. No map from labels to
supports is assumed injective.
-/
import FH.J86E_Slice

open FH.HI Filter
open scoped Topology
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} {α : Type*}

def touches (B : Book L J α) (a : α) (k : Fin J) (i : Link L) : Prop :=
  (i.fst, k) ∈ B.X a ∨ (i.snd, k) ∈ B.X a

def hits (B : Book L J α) (a : α) (k : Fin J) (i : Link L) : ℝ :=
  (if (i.fst, k) ∈ B.X a then 1 else 0) + (if (i.snd, k) ∈ B.X a then 1 else 0)

theorem hits_nonneg (B : Book L J α) (a : α) (k : Fin J) (i : Link L) :
    0 ≤ hits B a k i := by
  unfold hits
  split_ifs <;> norm_num

theorem hits_ge_one {B : Book L J α} {a : α} {k : Fin J} {i : Link L}
    (h : touches B a k i) : 1 ≤ hits B a k i := by
  rcases h with hx | hx <;> unfold hits <;> rw [if_pos hx] <;> split <;> norm_num

theorem hits_h8 {B : Book L J α} {n : ℕ} {δ : ℝ} (h8 : B.H8 n δ)
    (s : Finset α) (k : Fin J) (i : Link L) :
    ∑ a ∈ s, hits B a k i * (B.w a ^ n * B.mass a) ≤ 2 * δ := by
  simp only [hits, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, two_mul]
  exact add_le_add (h8 (i.fst, k) s) (h8 (i.snd, k) s)

def oneFee (B : Book L J α) (a : α) (k : Fin J) (i : Link L) : ℝ :=
  hits B a k i * B.mass a

def twoFee (B : Book L J α) (a : α) (k l : Fin J) : Table L :=
  fun i j => hits B a k i * B.mass a * hits B a l j

theorem oneFee_nonneg (B : Book L J α) (a : α) (k : Fin J) (i : Link L) :
    0 ≤ oneFee B a k i :=
  mul_nonneg (hits_nonneg B a k i) (B.nonneg a)

theorem twoFee_nonneg (B : Book L J α) (a : α) (k l : Fin J) (i j : Link L) :
    0 ≤ twoFee B a k l i j :=
  mul_nonneg (oneFee_nonneg B a k i) (hits_nonneg B a l j)

theorem twoFee_swap (B : Book L J α) (a : α) (k l : Fin J) (i j : Link L) :
    twoFee B a k l i j = twoFee B a l k j i := by unfold twoFee; ring

theorem oneFee_bound {B : Book L J α} {a : α} {k : Fin J} {i : Link L} {u A : ℝ}
    (hA : 0 ≤ A) (hm : u ≤ A * B.mass a) (hl : 0 < u → touches B a k i) :
    u ≤ A * oneFee B a k i := by
  by_cases hu : 0 < u
  · refine hm.trans <| mul_le_mul_of_nonneg_left ?_ hA
    exact le_mul_of_one_le_left (B.nonneg a) (hits_ge_one (hl hu))
  · exact (le_of_not_gt hu).trans (mul_nonneg hA (oneFee_nonneg B a k i))

theorem twoFee_bound {B : Book L J α} {a : α} {k l : Fin J} {i j : Link L} {u A : ℝ}
    (hA : 0 ≤ A) (hm : u ≤ A * B.mass a)
    (hl : 0 < u → touches B a k i ∧ touches B a l j) :
    u ≤ A * twoFee B a k l i j := by
  by_cases hu : 0 < u
  · refine (oneFee_bound hA hm (fun h => (hl h).1)).trans <|
      mul_le_mul_of_nonneg_left ?_ hA
    exact le_mul_of_one_le_right (oneFee_nonneg B a k i) (hits_ge_one (hl hu).2)
  · exact (le_of_not_gt hu).trans (mul_nonneg hA (twoFee_nonneg B a k l i j))

variable {B : Book L J α} {δ : ℝ}

theorem oneFee_fin (h8 : B.H8 0 δ) (k : Fin J) (i : Link L) (s : Finset α) :
    ∑ a ∈ s, oneFee B a k i ≤ 2 * δ := by
  simpa only [oneFee, pow_zero, one_mul] using hits_h8 h8 s k i

theorem oneFee_summable (h8 : B.H8 0 δ) (k : Fin J) (i : Link L) :
    Summable (fun a => oneFee B a k i) :=
  summable_of_sum_le (fun a => oneFee_nonneg B a k i) (oneFee_fin h8 k i)

theorem oneFee_sum (h8 : B.H8 0 δ) (k : Fin J) (i : Link L) :
    ∑' a, oneFee B a k i ≤ 2 * δ :=
  (oneFee_summable h8 k i).tsum_le_of_sum_le (oneFee_fin h8 k i)

variable [NeZero L]

/-- A translation of the torus permutes the initial sites even at the seam. -/
theorem hits_sum (B : Book L J α) (a : α) (k : Fin J) :
    ∑ i, hits B a k i = 4 * ((sites B a k).card : ℝ) := by
  have step (j : Bool) : ∑ x : HI.Site L, hits B a k (x, j) =
      2 * ((sites B a k).card : ℝ) := by
    let H : HI.Site L → ℝ := fun x => if (x, k) ∈ B.X a then 1 else 0
    change (∑ x, (H x + H ((Equiv.addRight (e1 L j)) x))) = _
    have eh : ∑ x, H x = ((sites B a k).card : ℝ) := by
      simpa [H] using (sites_count B a k 1).symm
    rw [Finset.sum_add_distrib, Equiv.sum_comp, eh, two_mul]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, step, step]
  ring

theorem twoFee_row (B : Book L J α) (a : α) (k l : Fin J) (i : Link L) :
    ∑ j, twoFee B a k l i j ≤ 32 * (hits B a k i * (B.w a^3 * B.mass a)) := by
  have hs := Finset.single_le_sum (f := fun t => ((sites B a t).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ l)
  rw [sites_sum] at hs
  unfold twoFee
  rw [← Finset.mul_sum, hits_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs.trans (B.card a)) (by norm_num : (0:ℝ) ≤ 4))
    (oneFee_nonneg B a k i)).trans ?_
  unfold oneFee
  exact le_of_eq (by ring)

theorem twoFee_fin_row (h8 : B.H8 3 δ) (k l : Fin J) (i : Link L) (s : Finset α) :
    ∑ j, ∑ a ∈ s, twoFee B a k l i j ≤ 64 * δ := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => twoFee_row B a k l i).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hits_h8 h8 s k i) (by norm_num : (0:ℝ) ≤ 32)).trans
    (le_of_eq (by ring))

theorem twoFee_fin_col (h8 : B.H8 3 δ) (k l : Fin J) (j : Link L) (s : Finset α) :
    ∑ i, ∑ a ∈ s, twoFee B a k l i j ≤ 64 * δ := by
  simp_rw [twoFee_swap B _ k l _ j]
  exact twoFee_fin_row h8 l k j s

theorem twoFee_summable (h8 : B.H8 3 δ) (k l : Fin J) (i j : Link L) :
    Summable (fun a => twoFee B a k l i j) := by
  refine summable_of_sum_le (fun a => twoFee_nonneg B a k l i j) (c := 64 * δ) (fun s => ?_)
  exact (Finset.single_le_sum (f := fun t => ∑ a ∈ s, twoFee B a k l i t)
    (fun t _ => Finset.sum_nonneg fun a _ => twoFee_nonneg B a k l i t)
    (Finset.mem_univ j)).trans (twoFee_fin_row h8 k l i s)

theorem twoFee_sum_row (h8 : B.H8 3 δ) (k l : Fin J) (i : Link L) :
    ∑ j, ∑' a, twoFee B a k l i j ≤ 64 * δ := by
  refine le_of_tendsto (f := fun s : Finset α => ∑ j, ∑ a ∈ s, twoFee B a k l i j)
    (x := atTop) ?_ (Eventually.of_forall (twoFee_fin_row h8 k l i))
  exact tendsto_finset_sum _ fun j _ => (twoFee_summable h8 k l i j).hasSum

theorem twoFee_sum_col (h8 : B.H8 3 δ) (k l : Fin J) (j : Link L) :
    ∑ i, ∑' a, twoFee B a k l i j ≤ 64 * δ := by
  simp_rw [twoFee_swap B _ k l _ j]
  exact twoFee_sum_row h8 l k j

/-- Deterministic AA total-variation matrix. The derivative normalization
is fixed independently of δ. -/
def aa (B : Book L J α) (A : ℝ) (k l : Fin J) : Table L :=
  fun i j => A * ∑' a, twoFee B a k l i j

omit [NeZero L] in
theorem aa_nonneg (B : Book L J α) {A : ℝ} (hA : 0 ≤ A) (k l : Fin J) (i j : Link L) :
    0 ≤ aa B A k l i j :=
  mul_nonneg hA (tsum_nonneg fun a => twoFee_nonneg B a k l i j)

theorem aa_test (h8 : B.H8 3 δ) {A : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ δ)
    (k l : Fin J) : TestBound (aa B A k l) (64 * A * δ) := by
  refine schur_test (by positivity) ?_ ?_
  · intro i
    simp_rw [abs_of_nonneg (aa_nonneg B hA k l i _)]
    unfold aa
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (twoFee_sum_row h8 k l i) hA).trans (le_of_eq (by ring))
  · intro j
    simp_rw [abs_of_nonneg (aa_nonneg B hA k l _ j)]
    unfold aa
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (twoFee_sum_col h8 k l j) hA).trans (le_of_eq (by ring))

def aaFin (B : Book L J α) (A : ℝ) (s : Finset α) (k l : Fin J) : Table L :=
  fun i j => A * ∑ a ∈ s, twoFee B a k l i j

omit [NeZero L] in
theorem aaFin_nonneg (B : Book L J α) {A : ℝ} (hA : 0 ≤ A) (s : Finset α) (k l : Fin J)
    (i j : Link L) : 0 ≤ aaFin B A s k l i j :=
  mul_nonneg hA (Finset.sum_nonneg fun a _ => twoFee_nonneg B a k l i j)

theorem aaFin_test (h8 : B.H8 3 δ) {A : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ δ)
    (s : Finset α) (k l : Fin J) : TestBound (aaFin B A s k l) (64 * A * δ) := by
  refine schur_test (by positivity) ?_ ?_
  · intro i
    simp_rw [abs_of_nonneg (aaFin_nonneg B hA s k l i _)]
    unfold aaFin
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (twoFee_fin_row h8 k l i s) hA).trans (le_of_eq (by ring))
  · intro j
    simp_rw [abs_of_nonneg (aaFin_nonneg B hA s k l _ j)]
    unfold aaFin
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (twoFee_fin_col h8 k l j s) hA).trans (le_of_eq (by ring))

end FH.J86.E
#print axioms FH.J86.E.aaFin_nonneg
#print axioms FH.J86.E.aaFin_test

#print axioms FH.J86.E.hits_nonneg
#print axioms FH.J86.E.hits_ge_one
#print axioms FH.J86.E.hits_h8
#print axioms FH.J86.E.oneFee_nonneg
#print axioms FH.J86.E.twoFee_nonneg
#print axioms FH.J86.E.twoFee_swap
#print axioms FH.J86.E.oneFee_bound
#print axioms FH.J86.E.twoFee_bound
#print axioms FH.J86.E.oneFee_fin
#print axioms FH.J86.E.oneFee_summable
#print axioms FH.J86.E.oneFee_sum
#print axioms FH.J86.E.hits_sum
#print axioms FH.J86.E.twoFee_row
#print axioms FH.J86.E.twoFee_fin_row
#print axioms FH.J86.E.twoFee_fin_col
#print axioms FH.J86.E.twoFee_summable
#print axioms FH.J86.E.twoFee_sum_row
#print axioms FH.J86.E.twoFee_sum_col
#print axioms FH.J86.E.aa_nonneg
#print axioms FH.J86.E.aa_test
