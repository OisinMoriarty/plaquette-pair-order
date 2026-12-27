/-
C86Q_Var. The total variation of finitely many functions on [0,t], defined by
dyadic partitions, so that it is measurable in a parameter by construction.
A bound ω(t-s) for the variation on every short interval, with ω(0+) = 0,
gives monotonicity, the lower bound by increments, and the same bound for the
increments of the variation. Also ϖ(0+) = 0 for ϖ of (H12).
-/
import FH.HR_Path

open Filter Topology MeasureTheory
noncomputable section
namespace FH.C86Q
open Classical

variable {C : Type} [Fintype C] {F : C → ℝ → ℝ} {ω : ℝ → ℝ} {s t : ℝ}

def gap (F : C → ℝ → ℝ) (x y : ℝ) : ℝ := ∑ c, |F c y - F c x|

theorem limsup_shift {u : ℕ → ℝ} (c : ℝ) {A B : ℝ} (ha : ∀ n, A ≤ u n) (hb : ∀ n, u n ≤ B) :
    limsup (fun n => u n + c) atTop = limsup u atTop + c := by
  have cb {v : ℕ → ℝ} {A : ℝ} (h : ∀ n, A ≤ v n) : IsCoboundedUnder (· ≤ ·) atTop v :=
    (isBoundedUnder_of ⟨A,h⟩ : IsBoundedUnder (· ≥ ·) atTop v).isCoboundedUnder_le
  exact ((OrderIso.addRight c).limsup_apply (f := atTop) (u := u) (isBoundedUnder_of ⟨B,hb⟩) (cb ha)
    (isBoundedUnder_of ⟨B+c, fun n => by simpa using hb n⟩) (cb (A := A+c) fun n => by simpa using ha n)).symm

theorem gap_self (x : ℝ) : gap F x x = 0 := by simp [gap]
theorem gap_nn (x y : ℝ) : 0 ≤ gap F x y := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem gap_comm (x y : ℝ) : gap F x y = gap F y x := Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
theorem gap_tri (x y z : ℝ) : gap F x z ≤ gap F x y + gap F y z := by
  unfold gap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have := abs_sub_le (F c z) (F c y) (F c x)
  linarith

/-- the bound of the variation on short intervals -/
def Short (F : C → ℝ → ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 → ∀ (n : ℕ) (x : ℕ → ℝ), x 0 = s → x n = t →
    (∀ m < n, x m ≤ x (m+1)) → ∑ m ∈ Finset.range n, gap F (x m) (x (m+1)) ≤ ω (t - s)

def dya (n m : ℕ) : ℝ := m / 2^n

theorem dya_mono (n : ℕ) {m k : ℕ} (h : m ≤ k) : dya n m ≤ dya n k := by
  unfold dya; gcongr
theorem dya_step (n m : ℕ) : dya n (m+1) - dya n m = (1/2)^n := by
  unfold dya; push_cast; rw [one_div, inv_pow]; ring
theorem dya_zero (n : ℕ) : dya n 0 = 0 := by simp [dya]
theorem dya_last (n : ℕ) : dya n (2^n) = 1 := by simp [dya]

def gridV (F : C → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2^n), gap F (min t (dya n m)) (min t (dya n (m+1)))

/-- total variation on [0,t] -/
def var (F : C → ℝ → ℝ) (t : ℝ) : ℝ := limsup (fun n => gridV F n t) atTop

def cl (s t x : ℝ) : ℝ := max s (min t x)

theorem cl_mono (s t : ℝ) {x y : ℝ} (h : x ≤ y) : cl s t x ≤ cl s t y :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem cl_zero (hs : 0 ≤ s) (n : ℕ) (ht : s ≤ t) : cl s t (dya n 0) = s := by
  rw [dya_zero]; exact max_eq_left ((min_le_right _ _).trans hs)
theorem cl_last (hst : s ≤ t) (ht : t ≤ 1) (n : ℕ) : cl s t (dya n (2^n)) = t := by
  rw [dya_last, cl, min_eq_left ht, max_eq_right hst]

theorem split_up (hst : s ≤ t) {a b : ℝ} (hab : a ≤ b) :
    gap F (min t a) (min t b) ≤ gap F (min s a) (min s b) + gap F (cl s t a) (cl s t b) := by
  unfold cl
  rcases le_total b s with h | h
  · rw [min_eq_right (h.trans hst), min_eq_right h, min_eq_right (hab.trans h),
      min_eq_right (hab.trans (h.trans hst))]
    linarith [gap_nn (F := F) (max s a) (max s b)]
  rcases le_total s a with h' | h'
  · rw [max_eq_right (le_min hst h'), max_eq_right (le_min hst h)]
    linarith [gap_nn (F := F) (min s a) (min s b)]
  · rw [min_eq_right (h'.trans hst), min_eq_right h', min_eq_left h, max_eq_left h', max_eq_right (le_min hst h)]
    exact gap_tri _ _ _

theorem split_low (hst : s ≤ t) {a b : ℝ} (hab : a ≤ b) :
    gap F (min s a) (min s b) + gap F (cl s t a) (cl s t b) ≤
      gap F (min t a) (min t b) + if a < s ∧ s < b then 2 * gap F s (min t b) else 0 := by
  unfold cl
  rcases le_or_gt b s with h | h
  · rw [if_neg (fun c => absurd c.2 (not_lt.mpr h)), min_eq_right (h.trans hst), min_eq_right h, min_eq_right (hab.trans h),
      min_eq_right (hab.trans (h.trans hst)), max_eq_left h, max_eq_left (hab.trans h), gap_self]
  rcases le_or_gt s a with h' | h'
  · rw [if_neg (fun c => absurd c.1 (not_lt.mpr h')), max_eq_right (le_min hst h'), max_eq_right (le_min hst h.le),
      min_eq_left h', min_eq_left h.le, gap_self]
    linarith
  · rw [if_pos ⟨h',h⟩, min_eq_right (h'.le.trans hst), min_eq_right h'.le, min_eq_left h.le, max_eq_left h'.le,
      max_eq_right (le_min hst h.le)]
    have := gap_tri (F := F) a (min t b) s
    rw [gap_comm (min t b) s] at this
    linarith

theorem grid_up (hst : s ≤ t) (n : ℕ) :
    gridV F n t ≤ gridV F n s + ∑ m ∈ Finset.range (2^n), gap F (cl s t (dya n m)) (cl s t (dya n (m+1))) := by
  unfold gridV
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => split_up hst (dya_mono n m.le_succ)

theorem tele (x : ℕ → ℝ) (n : ℕ) : gap F (x 0) (x n) ≤ ∑ m ∈ Finset.range n, gap F (x m) (x (m+1)) := by
  induction n with
  | zero => simp [gap_self]
  | succ n ih => rw [Finset.sum_range_succ]; exact (gap_tri _ (x n) _).trans (by linarith)

theorem once (n : ℕ) (s e : ℝ) (he : 0 ≤ e) :
    ∑ m ∈ Finset.range (2^n), (if dya n m < s ∧ s < dya n (m+1) then e else 0) ≤ e := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left he ?_
  have : (Finset.filter (fun m => dya n m < s ∧ s < dya n (m+1)) (Finset.range (2^n))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (h2.1.trans h1.2) (not_lt.mpr (dya_mono n h))
    · exact absurd (h1.1.trans h2.2) (not_lt.mpr (dya_mono n h))
  exact_mod_cast this

theorem grid_nn (n : ℕ) (t : ℝ) : 0 ≤ gridV F n t := Finset.sum_nonneg fun _ _ => gap_nn _ _

variable (h : Short F ω)
include h

theorem Short.gap (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) : gap F s t ≤ ω (t - s) := by
  have := h s t hs hst ht hh 1 (fun m => if m = 0 then s else t) (by simp) (by simp)
    (by intro m hm; interval_cases m; simpa using hst.le)
  simpa using this

theorem Short.cells (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) (n : ℕ) :
    ∑ m ∈ Finset.range (2^n), C86Q.gap F (cl s t (dya n m)) (cl s t (dya n (m+1))) ≤ ω (t - s) :=
  h s t hs hst ht hh _ (fun m => cl s t (dya n m)) (cl_zero hs n hst.le) (cl_last hst.le ht n)
    fun m _ => cl_mono _ _ (dya_mono n m.le_succ)

theorem Short.grid_step (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) (n : ℕ) :
    gridV F n t ≤ gridV F n s + ω (t - s) :=
  (grid_up hst.le n).trans (by linarith [h.cells hs hst ht hh n])

omit h in
theorem grid_zero (n : ℕ) : gridV F n 0 = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have p (k : ℕ) : min 0 (dya n k) = 0 := min_eq_left (by unfold dya; positivity)
  rw [p, p, gap_self]

theorem Short.bounded (hs : 0 ≤ t) (ht : t ≤ 1) : ∃ B, ∀ n, gridV F n t ≤ B := by
  have small : ∀ u, 0 ≤ u → u ≤ 1/2 → ∃ B, ∀ n, gridV F n u ≤ B := by
    intro u h0 h1
    rcases h0.eq_or_lt with e | e
    · subst e; exact ⟨0, fun n => (grid_zero n).le⟩
    · exact ⟨ω (u - 0), fun n => by simpa [grid_zero] using h.grid_step le_rfl e (by linarith) (by linarith) n⟩
  rcases le_or_gt t (1/2) with h1 | h1
  · exact small t hs h1
  · obtain ⟨B,hB⟩ := small (1/2) (by norm_num) le_rfl
    exact ⟨B + ω (t - 1/2), fun n => (h.grid_step (by norm_num) h1 ht (by linarith) n).trans (by linarith [hB n])⟩

theorem Short.bdd (hs : 0 ≤ t) (ht : t ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => gridV F n t) ∧ IsCoboundedUnder (· ≤ ·) atTop (fun n => gridV F n t) := by
  obtain ⟨B,hB⟩ := h.bounded hs ht
  exact ⟨isBoundedUnder_of ⟨B,hB⟩, (isBoundedUnder_of ⟨0, fun n => grid_nn n t⟩ : IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le⟩

theorem Short.upper (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) :
    var F t - var F s ≤ ω (t - s) := by
  have bs := h.bdd hs (hst.le.trans ht)
  have bt := h.bdd (hs.trans hst.le) ht
  have e : limsup (fun n => gridV F n s + ω (t-s)) atTop = var F s + ω (t-s) := 
    let ⟨_,hB⟩ := h.bounded hs (hst.le.trans ht); limsup_shift _ (grid_nn · s) hB
  have : var F t ≤ limsup (fun n => gridV F n s + ω (t-s)) atTop := by
    refine limsup_le_limsup (Eventually.of_forall fun n => h.grid_step hs hst ht hh n) bt.2 ?_
    obtain ⟨B,hB⟩ := h.bounded hs (hst.le.trans ht)
    exact isBoundedUnder_of ⟨B + ω (t-s), fun n => by linarith [hB n]⟩
  linarith

theorem Short.lower (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    C86Q.gap F s t ≤ var F t - var F s := by
  rcases hst.eq_or_lt with e | hst'
  · subst e; simp [gap_self]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have bs := h.bdd hs (hst.trans ht)
  have bt := h.bdd (hs.trans hst) ht
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), ω δ < ε/2 := hω (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp small
  have hr : 0 < r := hr
  have hn : ∀ᶠ n : ℕ in atTop, ((1:ℝ)/2)^n < min r (1/2) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds (by positivity))
  have key : ∀ᶠ n : ℕ in atTop, gridV F n s + (C86Q.gap F s t - ε) ≤ gridV F n t := by
    filter_upwards [hn] with n hn
    have h1 : ∑ m ∈ Finset.range (2^n), (C86Q.gap F (min s (dya n m)) (min s (dya n (m+1))) +
        C86Q.gap F (cl s t (dya n m)) (cl s t (dya n (m+1)))) ≤
        ∑ m ∈ Finset.range (2^n), (C86Q.gap F (min t (dya n m)) (min t (dya n (m+1))) +
          if dya n m < s ∧ s < dya n (m+1) then ε else 0) := by
      refine Finset.sum_le_sum fun m _ => (split_low hst (dya_mono n m.le_succ)).trans ?_
      refine add_le_add le_rfl ?_
      split_ifs with hc
      · have hd := dya_step n m
        have p1 : s < min t (dya n (m+1)) := lt_min hst' hc.2
        have p2 : min t (dya n (m+1)) - s < min r (1/2) := by
          have := min_le_right t (dya n (m+1)); linarith [hc.1]
        have g := h.gap hs p1 ((min_le_left _ _).trans ht) (p2.le.trans (min_le_right _ _))
        have g' : ω (min t (dya n (m+1)) - s) < ε/2 := hball ⟨by linarith, p2.trans_le (min_le_left _ _)⟩
        linarith
      · exact le_rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 := once n s ε hε.le
    have h3 := tele (F := F) (fun m => cl s t (dya n m)) (2^n)
    simp only [cl_zero hs n hst, cl_last hst ht n] at h3
    unfold gridV
    linarith
  have e : limsup (fun n => gridV F n s + (C86Q.gap F s t - ε)) atTop = var F s + (C86Q.gap F s t - ε) :=
    let ⟨_,hB⟩ := h.bounded hs (hst.trans ht); limsup_shift _ (grid_nn · s) hB
  have : limsup (fun n => gridV F n s + (C86Q.gap F s t - ε)) atTop ≤ var F t := by
    refine limsup_le_limsup key ?_ bt.1
    exact (isBoundedUnder_of ⟨C86Q.gap F s t - ε, fun n => by change _ ≤ _; linarith [grid_nn (F := F) n s]⟩ :
      IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
  linarith

omit h

theorem var_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → C → ℝ → ℝ} (t : ℝ)
    (hF : ∀ c u, 0 ≤ u → u ≤ 1 → Measurable fun w => F w c u) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Measurable fun w => var (F w) t := by
  refine Measurable.limsup fun n => ?_
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun c _ => ?_
  have p (k : ℕ) : 0 ≤ min t (dya n k) ∧ min t (dya n k) ≤ 1 :=
    ⟨le_min h0 (by unfold dya; positivity), (min_le_left _ _).trans h1⟩
  exact continuous_abs.measurable.comp ((hF c _ (p _).1 (p _).2).sub (hF c _ (p _).1 (p _).2))

/-- ϖ(δ) → 0 as δ → 0+ at fixed R₀ and δ₀. -/
theorem varpi_zero {Cs cs ν δ₀ R₀ : ℝ} (hcs : 0 < cs) (hν : 0 < ν) (hd : 0 ≤ δ₀) (hC : 0 ≤ Cs) :
    Tendsto (HR.varpi Cs cs ν δ₀ R₀) (𝓝[>] 0) (𝓝 0) := by
  have hL : Tendsto (fun δ : ℝ => |Real.log δ|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun δ : ℝ => Cs * Real.exp (-(cs * |Real.log δ| ^ (ν/4)))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => cs * |Real.log δ| ^ (ν/4)) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_atTop (by positivity)).comp hL).const_mul_atTop hcs
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul Cs
  have h1 : Tendsto (fun δ : ℝ => Real.exp (-(|Real.log δ| - Cs * |Real.log δ| ^ ((3:ℝ)/4)))) (𝓝[>] 0) (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have g : Tendsto (fun L : ℝ => L - Cs * L ^ ((3:ℝ)/4)) atTop atTop := by
      have k : Tendsto (fun L : ℝ => L ^ ((3:ℝ)/4) * (L ^ ((1:ℝ)/4) - Cs)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-Cs) (tendsto_rpow_atTop (by norm_num)))
      refine k.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      rw [mul_sub, ← Real.rpow_add hL]; norm_num; ring
    exact g.comp hL
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    unfold HR.varpi
    refine add_nonneg ?_ (le_min hd (by positivity))
    split_ifs <;> positivity
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ hδ1
    have hδ : 0 < δ := hδ
    unfold HR.varpi
    refine add_le_add ?_ (min_le_right _ _)
    have e : δ * Real.exp (Cs * |Real.log δ| ^ ((3:ℝ)/4)) = Real.exp (-(|Real.log δ| - Cs * |Real.log δ| ^ ((3:ℝ)/4))) := by
      rw [abs_of_neg (Real.log_neg hδ hδ1.2)]
      conv_lhs => rw [← Real.exp_log hδ]
      rw [Real.log_exp, ← Real.exp_add]; congr 1; ring
    split_ifs
    · exact e.le
    · positivity

#print axioms Short.upper
#print axioms Short.lower
#print axioms var_meas
#print axioms varpi_zero
end FH.C86Q
