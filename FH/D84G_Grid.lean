import FH.D84G_Base
import FH.HY_H13a

/-! H.10(d) on a finite grid. The deterministic comparison is simultaneous in
the prefix endpoint. The majorant squares to a finite sum times the level count. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

/-- A block of 2^j fine steps has exactly the endpoints at depth d-j. -/
theorem tick_block {d j : ℕ} (hj : j ≤ d) (i : ℕ) :
    tick d (i * 2^j) = tick (d-j) i := by
  unfold tick
  push_cast
  rw [show (2:ℝ)^d = (2:ℝ)^(d-j) * 2^j by rw [← pow_add, Nat.sub_add_cancel hj]]
  exact mul_div_mul_right _ _ (by positivity)

/-- All prefixes, including the two endpoints, for an arbitrary primitive u. -/
theorem dyadic_prefix (u : ℝ → ℝ) (d m : ℕ) (hm : m ≤ 2^d) :
    |u (tick d m) - u 0| ≤ Real.sqrt (((d:ℝ)+1) *
      ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (2^j),
        (u (tick j (i+1)) - u (tick j i))^2) := by
  let e (j : ℕ) := ∑ i ∈ Finset.range (2^j), (u (tick j (i+1)) - u (tick j i))^2
  have he (j : ℕ) : 0 ≤ e j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let x (l : ℕ) := u (tick d (l+1)) - u (tick d l)
  have xsum : ∑ l ∈ Finset.range m, x l = u (tick d m) - u 0 := by
    exact (Finset.sum_range_sub (fun i => u (tick d i)) m).trans (by rw [tick_zero])
  have dy (j : ℕ) (hj : j ≤ d) (i : ℕ) :
      FH.HY.dy x j i = u (tick (d-j) (i+1)) - u (tick (d-j) i) := by
    exact (Finset.sum_Ico_sub (fun l => u (tick d l))
      (Nat.mul_le_mul_right (2^j) (Nat.le_succ i))).trans (by rw [tick_block hj, tick_block hj])
  have reindex : (∑ j ∈ Finset.range (d+1), Real.sqrt
      (∑ i ∈ Finset.range (2^(d-j)), (FH.HY.dy x j i)^2)) =
      ∑ j ∈ Finset.range (d+1), Real.sqrt (e j) := by
    rw [← Finset.sum_range_reflect (fun j => Real.sqrt (e j)) (d+1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [e, Nat.add_sub_cancel, dy j hj']
  rw [← xsum]
  refine (FH.HY.prefix_dyadic x d m hm).trans (reindex.le.trans ?_)
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (d+1))
    (fun _ => (1:ℝ)) (fun j => Real.sqrt (e j))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one, Real.sq_sqrt (he _)] using h

variable {L : ℕ} [NeZero L] (Q : Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ)
  (w : Link L → ℝ) (k : ℕ)

/-- The sum of squares of the signed increments at one level. -/
def level (j : ℕ) (ω : Q.Ω) : ℝ :=
  ∑ i ∈ Finset.range (2^j), (Q.X F w k (tick j i) (tick j (i+1)) ω)^2

/-- A simultaneous majorant of all grid prefixes at depth d. -/
def grid (d : ℕ) (ω : Q.Ω) : ℝ :=
  Real.sqrt (((d:ℝ)+1) * ∑ j ∈ Finset.range (d+1), level Q F w k j ω)

theorem grid_sq (d : ℕ) (ω : Q.Ω) :
    grid Q F w k d ω ^ 2 = ((d:ℝ)+1) *
      ∑ j ∈ Finset.range (d+1), level Q F w k j ω :=
  Real.sq_sqrt (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem grid_prefix (d : ℕ) (ω : Q.Ω) (m : ℕ) (hm : m ≤ 2^d) :
    |Q.X F w k 0 (tick d m) ω| ≤ grid Q F w k d ω := by
  let u (s : ℝ) := ∑ i, w i * F i k s ω
  have hx (s t : ℝ) : Q.X F w k s t ω = u t - u s := by
    simp only [Path.X, Path.inc, mul_sub, Finset.sum_sub_distrib, u]
  simp only [grid, level, hx]
  exact dyadic_prefix u d m hm

#print axioms tick_block
#print axioms dyadic_prefix
#print axioms grid_sq
#print axioms grid_prefix
end FH.HR.D84G
