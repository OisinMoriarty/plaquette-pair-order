/-
FH.W13_Steps. The readout norm of one path which is a sum of a constant and finitely many steps: every unit time cell
pays for the value at its left end, every step pays once. Neither the number of samples nor the length enters.
-/
import FH.W13_Count
import FH.C86Z_Readout
open MeasureTheory Filter Topology
noncomputable section
namespace FH.W13.Phys
open Classical FH.C86Z

variable {J : ℕ} {T : Type} [Fintype T] (r : Readout J T) {B : ℝ}

def rnorm (f : ℝ → ℝ) : ℝ := ∑ t, ‖r.read t f‖

theorem rnorm_congr {f g : ℝ → ℝ} (h : ∀ u : ℝ, 0 ≤ u → u ≤ J → f u = g u) : rnorm r f = rnorm r g :=
  Finset.sum_congr rfl fun t _ => by rw [r.congr t f g h]

theorem rnorm_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 J) :
    rnorm r (fun u => ∑ i ∈ s, f i u) ≤ ∑ i ∈ s, rnorm r (f i) := by
  unfold rnorm
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [r.sum t h]
  exact norm_sum_le _ _

/-- the k-th closed-open cell, the last one closed -/
def tcell (J k : ℕ) : Set ℝ := {u | (k:ℝ) ≤ u ∧ (u < k+1 ∨ k+1 = J ∧ u ≤ J)}

theorem tcell_sub (J k : ℕ) : tcell J k ⊆ Set.Icc (k:ℝ) (k+1) := by
  rintro u ⟨h,h'⟩
  refine ⟨h,?_⟩
  rcases h' with h' | ⟨e,h'⟩
  · exact h'.le
  · rw [← e] at h'; push_cast at h'; exact h'

theorem tcell_conn (J k : ℕ) : (tcell J k).OrdConnected := by
  refine ⟨fun u hu v hv w hw => ⟨hu.1.trans hw.1,?_⟩⟩
  rcases hv.2 with h | ⟨e,h⟩
  · exact .inl (hw.2.trans_lt h)
  · exact .inr ⟨e,hw.2.trans h⟩

theorem tcell_cover {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ J) (hJ : 0 < J) :
    ∃ k ∈ Finset.range J, u ∈ tcell J k ∧ ∀ l ∈ Finset.range J, u ∈ tcell J l → l = k := by
  rcases h1.eq_or_lt with h | h
  · refine ⟨J-1,Finset.mem_range.2 (by omega),⟨?_,.inr ⟨by omega,h1⟩⟩,fun l hl m => ?_⟩
    · rw [h]; exact_mod_cast Nat.sub_le J 1
    · have hl := Finset.mem_range.1 hl
      rcases m.2 with q | q
      · rw [h] at q
        have : J < l+1 := by exact_mod_cast q
        omega
      · omega
  · have hf : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le h0
    refine ⟨⌊u⌋₊,Finset.mem_range.2 ((Nat.floor_lt h0).2 h),⟨hf,.inl (Nat.lt_floor_add_one u)⟩,fun l hl m => ?_⟩
    have hl := Finset.mem_range.1 hl
    refine ((Nat.floor_eq_iff h0).2 ⟨m.1,?_⟩).symm
    rcases m.2 with q | ⟨q,_⟩
    · exact q
    · rw [← q] at h; push_cast at h; exact h

theorem conn_int {I : Set ℝ} (h : I.OrdConnected) (a : ℝ) :
    IntervalIntegrable (I.indicator fun _ => a) volume 0 J :=
  (intervalIntegrable_const (c := a)).mono_fun
    ((measurable_const.indicator h.measurableSet).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => by
      dsimp only
      rw [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)

/-- **The step bound.** -/
theorem rnorm_step (hJ : 0 < J) (hB : 0 ≤ B)
    (hr : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|)
    {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (z : ℝ) (a : ι → ℝ) (U : ι → Set ℝ) (hU : ∀ i, IsUpperSet (U i))
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ J → f u = z + ∑ i, (U i).indicator (fun _ => a i) u) :
    rnorm r f ≤ B * (∑ k ∈ Finset.range J, |f k| + ∑ i, |a i|) := by
  let I : ℕ → ι → Set ℝ := fun k i => if (k:ℝ) ∈ U i then ∅ else tcell J k ∩ U i
  have cI : ∀ k i, (I k i).OrdConnected := by
    intro k i
    simp only [I]
    split_ifs
    · exact Set.ordConnected_empty
    · exact (tcell_conn J k).inter (hU i).ordConnected
  have sI : ∀ k i, I k i ⊆ Set.Icc (k:ℝ) (k+1) := by
    intro k i
    simp only [I]
    split_ifs
    · exact Set.empty_subset _
    · exact Set.inter_subset_left.trans (tcell_sub J k)
  let g : ℕ → Option ι → ℝ → ℝ := fun k o => o.elim ((tcell J k).indicator fun _ => f k) fun i => (I k i).indicator fun _ => a i
  have gi : ∀ k o, IntervalIntegrable (g k o) volume 0 J := by
    intro k o
    cases o with
    | none => exact conn_int (tcell_conn J k) _
    | some i => exact conn_int (cI k i) _
  have e : ∀ u : ℝ, 0 ≤ u → u ≤ J → f u = ∑ k ∈ Finset.range J, ∑ o, g k o u := by
    intro u h0 h1
    obtain ⟨k,hk,hu,ho⟩ := tcell_cover h0 h1 hJ
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [Fintype.sum_option]
      simp only [g, Option.elim]
      rw [Set.indicator_of_mem hu, hf u h0 h1, hf k (by positivity) (by exact_mod_cast (Finset.mem_range.1 hk).le),
        add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [I]
      by_cases hki : (k:ℝ) ∈ U i
      · rw [if_pos hki, Set.indicator_of_mem hki, Set.indicator_of_mem (hU i hu.1 hki), Set.indicator_empty, add_zero]
      · rw [if_neg hki, Set.indicator_of_notMem hki, zero_add, Set.indicator_apply, Set.indicator_apply]
        simp [hu]
    · intro l hl hn
      have hn' : u ∉ tcell J l := fun h => hn (ho l hl h)
      refine Finset.sum_eq_zero fun o _ => ?_
      cases o with
      | none =>
        show (tcell J l).indicator (fun _ => f l) u = 0
        exact Set.indicator_of_notMem hn' _
      | some i =>
        have hq : u ∉ I l i := by
          intro h
          simp only [I] at h
          split_ifs at h
          · exact h.elim
          · exact hn' h.1
        show (I l i).indicator (fun _ => a i) u = 0
        exact Set.indicator_of_notMem hq _
  rw [rnorm_congr r e]
  refine (rnorm_sum r _ _ fun k _ => ?_).trans ?_
  · have := IntervalIntegrable.sum (Finset.univ (α := Option ι)) (f := g k) fun o _ => gi k o
    convert this using 1
    funext u
    exact (Finset.sum_apply _ _ _).symm
  have one : ∀ i, ∑ k ∈ Finset.range J, rnorm r (g k (some i)) ≤ B * |a i| := by
    intro i
    by_cases hne : ∃ k ∈ Finset.range J, (I k i).Nonempty
    · obtain ⟨k,hk,u,hu⟩ := hne
      rw [Finset.sum_eq_single_of_mem k hk]
      · exact hr k _ _ (cI k i) (sI k i)
      · intro l hl hn
        have : I l i = ∅ := by
          by_contra hq
          obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.2 hq
          have key : ∀ {p q : ℕ} {s t : ℝ}, s ∈ I p i → t ∈ I q i → p < q → False := by
            intro p q s t hs ht hpq
            have hs' := sI p i hs
            simp only [I] at hs ht
            by_cases h1 : (p:ℝ) ∈ U i
            · rw [if_pos h1] at hs; exact hs.elim
            by_cases h2 : (q:ℝ) ∈ U i
            · rw [if_pos h2] at ht; exact ht.elim
            rw [if_neg h1] at hs
            exact h2 (hU i (hs'.2.trans (by exact_mod_cast hpq)) hs.2)
          rcases lt_or_gt_of_ne hn with h | h
          · exact key hv hu h
          · exact key hu hv h
        have : g l (some i) = 0 := by
          simp only [g, Option.elim]
          rw [this, Set.indicator_empty]; rfl
        unfold rnorm
        rw [this]
        exact Finset.sum_eq_zero fun t _ => by rw [r.zero, norm_zero]
    · push_neg at hne
      refine (Finset.sum_eq_zero fun k hk => ?_).trans_le (by positivity)
      have : g k (some i) = 0 := by
        simp only [g, Option.elim]
        rw [hne k hk, Set.indicator_empty]; rfl
      unfold rnorm
      rw [this]
      exact Finset.sum_eq_zero fun t _ => by rw [r.zero, norm_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range J, ∑ o, rnorm r (g k o) := Finset.sum_le_sum fun k _ => rnorm_sum r _ _ fun o _ => gi k o
    _ = ∑ k ∈ Finset.range J, rnorm r (g k none) + ∑ i, ∑ k ∈ Finset.range J, rnorm r (g k (some i)) := by
      simp only [Fintype.sum_option, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range J)]
    _ ≤ ∑ k ∈ Finset.range J, B * |f k| + ∑ i, B * |a i| := add_le_add
      (Finset.sum_le_sum fun k _ => hr k _ _ (tcell_conn J k) (tcell_sub J k)) (Finset.sum_le_sum fun i _ => one i)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]

#print axioms rnorm_step
end FH.W13.Phys
