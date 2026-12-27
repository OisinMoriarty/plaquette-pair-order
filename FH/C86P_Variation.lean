/-
Finite-measure bounds on every partition.  Mesh size and number of samples
do not occur on the right, and no simplicity of the event times is imposed.
-/
import FH.C86P_Events

open FH.HR
noncomputable section
namespace FH.C86P
variable {V E ι : Type*}

theorem intervalSum_abs (a : ι → ℝ) (u : ι → ℝ) (l : List ι) (s t : ℝ) :
    |intervalSum a u l s t| ≤ intervalSum (fun i => |a i|) u l s t := by
  induction l with
  | nil => simp [intervalSum]
  | cons i l ih =>
    simp only [intervalSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add (by split <;> simp) ih)

/-- Tests consecutive ordered cuts even if some bins are empty. -/
theorem partition_abs (a : ι → ℝ) (u : ι → ℝ) (l : List ι)
    {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ} (P : Path.Part n τ δ) :
    ∑ m ∈ Finset.range n, |intervalSum a u l (τ m) (τ (m+1))| ≤
      intervalSum (fun i => |a i|) u l 0 1 := by
  let A := prefixAt (fun i => |a i|) u l
  calc
    _ ≤ ∑ m ∈ Finset.range n, (A (τ (m+1)) - A (τ m)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      unfold A
      rw [prefixAt_sub _ _ _ (P.mono m (Finset.mem_range.mp hm))]
      exact intervalSum_abs a u l _ _
    _ = _ := by
      rw [Finset.sum_range_sub (fun m => A (τ m)), P.o, P.z]
      exact prefixAt_sub _ _ _ zero_le_one

variable [Fintype E]

/-- In-cell total cost includes events exactly at 1, never at 0. -/
def cost (l : List (Event V E)) : ℝ :=
  intervalSum (fun a => ∑ e, |a.flow e|) Event.time l 0 1

theorem cost_eq (l : List (Event V E)) :
    cost l = ∑ e, intervalSum (fun a => |a.flow e|) Event.time l 0 1 := by
  induction l with
  | nil => simp [cost, intervalSum]
  | cons a l ih =>
    by_cases ha : 0 < a.time ∧ a.time ≤ 1
    · simp only [cost, intervalSum, List.map_cons, List.sum_cons, if_pos ha,
        Finset.sum_add_distrib] at ih ⊢
      rw [ih]
    · simpa only [cost, intervalSum, List.map_cons, List.sum_cons, if_neg ha,
        zero_add] using ih

theorem cost_le (l : List (Event V E)) (d : Event V E → ℝ)
    (h : ∀ a ∈ l, ∑ e, |a.flow e| ≤ d a) :
    cost l ≤ intervalSum d Event.time l 0 1 := by
  induction l with
  | nil => simp [cost, intervalSum]
  | cons a l ih =>
    specialize ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [cost, intervalSum, List.map_cons, List.sum_cons] at ih ⊢
    exact add_le_add (by split; exact h a List.mem_cons_self; exact le_rfl) ih

theorem current_var (q : V → ℝ) (l : List (Event V E))
    {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ} (P : Path.Part n τ δ) :
    ∑ m ∈ Finset.range n, ∑ e, |(bare q l).2 e (τ (m+1)) - (bare q l).2 e (τ m)| ≤
    cost l := by
  rw [cost_eq, Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  refine le_trans ?_ (partition_abs (fun a => a.flow e) Event.time l P)
  refine Finset.sum_le_sum fun m hm => ?_
  rw [bare_current q l e (P.mono m (Finset.mem_range.mp hm))]

variable [Fintype V] (src dst : E → V)

/-- Sharp universal factor from incidence, also valid for a loop. -/
theorem variation_of_row (B : V → ℝ) (C : E → ℝ)
    (h : ∀ g : V → ℝ, ∑ x, g x * B x = ∑ e, (g (dst e) - g (src e)) * C e) :
    ∑ x, |B x| ≤ 2 * ∑ e, |C e| := by
  let g : V → ℝ := fun x => if 0 ≤ B x then 1 else -1
  have e1 (x : V) : |B x| = g x * B x := by
    unfold g
    split
    · rename_i ha
      simp [abs_of_nonneg ha]
    · rename_i ha
      simp [abs_of_neg (lt_of_not_ge ha)]
  have eg (x : V) : |g x| = 1 := by unfold g; split <;> norm_num
  simp only [e1]
  rw [h g, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine le_trans (abs_sub _ _) ?_
  rw [eg, eg]
  norm_num

theorem density_var (q : V → ℝ) (l : List (Event V E))
    (h : ∀ a ∈ l, a.Local src dst) {n : ℕ} {τ : ℕ → ℝ} {δ : ℝ}
    (P : Path.Part n τ δ) :
    ∑ m ∈ Finset.range n, ∑ x, |(bare q l).1 x (τ (m+1)) - (bare q l).1 x (τ m)| ≤
    2 * cost l := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (current_var q l P) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  exact variation_of_row src dst _ _ fun g =>
    bare_interval src dst q l h g (P.mono m (Finset.mem_range.mp hm))

#print axioms intervalSum_abs
#print axioms partition_abs
#print axioms cost_eq
#print axioms cost_le
#print axioms current_var
#print axioms variation_of_row
#print axioms density_var
end FH.C86P
