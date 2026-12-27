/-
Separate the clocks of the prescribed single-site corrections. All corrections
approach the old action from the left except at the upper temporal face,
where the incoming letter must still be available to the interior.
-/
import FH.Port_Dense
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Sync
open Classical Lens General
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
  {a b : HB d J} {r s t H : ℝ} {x y : Pl d} {X : Finset ℝ}
  {c : ℝ → Pl d → ℝ}

structure Plan (J : ℕ) (H : ℝ) (X : Finset ℝ) (c : ℝ → Pl d → ℝ) : Prop where
  pos : ∀ r ∈ X, ∀ x, 0 < c r x
  lim : ∀ r ∈ X, ∀ x, c r x < J
  early : ∀ r ∈ X, r ≠ H → ∀ x, c r x < r
  late : ∀ x, H < c H x
  inj : ∀ r ∈ X, Function.Injective (c r)
  sep : ∀ r ∈ X, ∀ s ∈ X, r < s → ∀ x y, max r (c r x) < min s (c s y)

def code (x : Pl d) : ℝ := (((Fintype.equivFin (Pl d)) x).val : ℝ) + 1

omit [NeZero d] [NeZero J] in
theorem code_pos (x : Pl d) : 0 < code x := by unfold code; positivity

omit [NeZero d] [NeZero J] in
theorem code_inj : Function.Injective (code (d:=d)) := by
  intro x y h
  apply (Fintype.equivFin (Pl d)).injective
  apply Fin.ext
  exact_mod_cast add_right_cancel h

def perturb (H : ℝ) (n : ℕ) (r : ℝ) (x : Pl d) :=
  let u := code x * (1 / ((n : ℝ) + 1))
  if r = H then r + u else r - u

omit [NeZero d] [NeZero J] in
theorem close (H r : ℝ) (x : Pl d) :
    Tendsto (fun n => perturb H n r x) atTop (𝓝 r) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (code x)
  by_cases he : r = H
  · simpa only [perturb,if_pos he,mul_zero,add_zero] using h.const_add r
  · simpa only [perturb,if_neg he,mul_zero,sub_zero] using tendsto_const_nhds.sub h (a:=r)

omit [NeZero d] [NeZero J] in
theorem unique (H r : ℝ) (n : ℕ) :
    Function.Injective (perturb (d:=d) H n r) := by
  have hc : 0 < (1 : ℝ) / ((n:ℝ)+1) := by positivity
  intro x y h
  apply code_inj
  apply mul_right_cancel₀ hc.ne'
  unfold perturb at h
  split at h
  · exact add_left_cancel h
  · exact sub_right_inj.mp h

omit [NeZero d] [NeZero J] in
theorem ordered (H : ℝ) (hrs : r < s) (x y : Pl d) :
    ∀ᶠ n in atTop, max r (perturb H n r x) < min s (perturb H n s y) := by
  have a : Tendsto (fun n => max r (perturb H n r x)) atTop (𝓝 r) := by
    simpa only [max_self] using (tendsto_const_nhds (x:=r)).max (close H r x)
  have b : Tendsto (fun n => min s (perturb H n s y)) atTop (𝓝 s) := by
    simpa only [min_self] using (tendsto_const_nhds (x:=s)).min (close H s y)
  simpa only [Pi.sub_apply,sub_pos] using (b.sub a).eventually (lt_mem_nhds (sub_pos.mpr hrs))

omit [NeZero J] in
theorem planned (d : ℕ) (hX : ∀ r ∈ X, 0 < r ∧ r ≤ J) (hi : H < J) :
    ∀ᶠ n in atTop, Plan J H X (perturb (d:=d) H n) := by
  have a : ∀ᶠ n in atTop, ∀ r ∈ X, ∀ x : Pl d, 0 < perturb H n r x := by
    rw [Filter.eventually_all_finset]
    intro r hr
    rw [Filter.eventually_all]
    exact fun x => (close H r x).eventually (lt_mem_nhds (hX r hr).1)
  have b : ∀ᶠ n in atTop, ∀ x : Pl d, perturb H n H x < J := by
    rw [Filter.eventually_all]
    exact fun x => (close H H x).eventually (gt_mem_nhds hi)
  have e : ∀ᶠ n in atTop, ∀ r ∈ X, ∀ s ∈ X, r < s →
      ∀ x y : Pl d, max r (perturb H n r x) < min s (perturb H n s y) := by
    rw [Filter.eventually_all_finset]
    intro r _
    rw [Filter.eventually_all_finset]
    intro s _
    by_cases h : r < s
    · simp only [h, forall_const]
      simp only [Filter.eventually_all]
      exact ordered H h
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [a,b,e] with n hn hb he
  have u (x : Pl d) : 0 < code x * (1 / ((n:ℝ) + 1)) := mul_pos (code_pos _) (by positivity)
  have f (r : ℝ) (h : r ≠ H) (x : Pl d) : perturb H n r x < r := by
    simpa only [perturb,if_neg h,sub_lt_self_iff] using u x
  refine ⟨hn,?_,fun r _ => f r,?_,fun r _ => unique H r n,he⟩
  · intro r hr x
    by_cases h : r = H
    · exact h.symm ▸ hb x
    exact (f r h x).trans_le (hX r hr).2
  · intro x
    simpa only [perturb,if_true,lt_add_iff_pos_right] using u x

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.planned
