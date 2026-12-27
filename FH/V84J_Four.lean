/-
V84J. The exact side of (H22): each density is averaged symmetrically about
the time of its own current. Both orders of the currents, the seam and the
diagonal are included. The two averages are independent.
-/
import FH.V84T_Limit
import FH.HY_All

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84J
open FH.V84T
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}

/-- ½{W,J} -/
def sym (W J : Matrix n n ℂ) : Matrix n n ℂ := (1/2:ℂ) • (W * J + J * W)

theorem hz_mul (hY : Herm Y) (A B : Matrix n n ℂ) (s : ℝ) :
    hz Y (A * B) s = hz Y A s * hz Y B s := by
  unfold hz
  calc _ = gexp (-s) Y * A * (gexp s Y * gexp (-s) Y) * B * gexp s Y := by
        rw [V84T.gexp_add hY, add_neg_cancel, V84T.gexp_zero hY]; simp only [mul_assoc, one_mul]
    _ = _ := by simp only [mul_assoc]

theorem hz_add (A B : Matrix n n ℂ) (s : ℝ) : hz Y (A + B) s = hz Y A s + hz Y B s := by
  unfold hz; rw [mul_add, add_mul]

theorem hz_smul (c : ℂ) (A : Matrix n n ℂ) (s : ℝ) : hz Y (c • A) s = c • hz Y A s := by
  unfold hz; rw [mul_smul_comm, smul_mul_assoc]

theorem hz_sym (hY : Herm Y) (W J : Matrix n n ℂ) (s : ℝ) :
    hz Y (sym W J) s = (1/2:ℂ) • (hz Y W s * hz Y J s + hz Y J s * hz Y W s) := by
  unfold sym
  rw [hz_smul, hz_add, hz_mul hY, hz_mul hY]

/-- ordered pair -/
def pairv (β : ℝ) (Y F G : Matrix n n ℂ) (t t' : ℝ) : ℂ :=
  if t' < t then (gexp β Y * (hz Y F t * hz Y G t')).trace
  else (gexp β Y * (hz Y G t' * hz Y F t)).trace

/-- the two-point function, F leading by u -/
def corr (β : ℝ) (Y F G : Matrix n n ℂ) (u : ℝ) : ℂ := (gexp β Y * (hz Y F u * G)).trace

theorem corr_cont (hY : Herm Y) (β : ℝ) (F G : Matrix n n ℂ) : Continuous (corr β Y F G) :=
  Continuous.matrix_trace (continuous_const.matrix_mul
    ((hz_continuous hY F).matrix_mul continuous_const))

theorem pairv_gt (hY : Herm Y) (β : ℝ) (F G : Matrix n n ℂ) {t t' : ℝ} (h : t' < t) :
    pairv β Y F G t t' = corr β Y F G (t - t') := by
  have := tr_shift hY β t' [(F, t-t'), (G, 0)]
  simp only [List.map_cons, List.map_nil, sub_add_cancel, zero_add, tr, prodz, List.prod_cons,
    List.prod_nil, mul_one, hz_zero hY] at this
  rw [pairv, if_pos h]
  exact this

theorem pairv_lt (hY : Herm Y) (β : ℝ) (F G : Matrix n n ℂ) {t t' : ℝ} (h : t ≤ t') :
    pairv β Y F G t t' = corr β Y F G (t - t' + β) := by
  have h1 := tr_rotate hY β [(G, t')] F t
  have h2 := tr_shift hY β t' [(F, t-t'+β), (G, 0)]
  simp only [List.map_cons, List.map_nil, zero_add, tr, prodz, List.prod_cons, List.cons_append,
    List.nil_append, List.prod_nil, mul_one, hz_zero hY] at h1 h2
  rw [show t - t' + β + t' = t + β by ring] at h2
  rw [pairv, if_neg (not_lt.mpr h)]
  exact h1.symm.trans h2

/-- One current position is free on the circle: this is the factor β. -/
theorem pair_inner (hY : Herm Y) {β t' : ℝ} (h0 : 0 ≤ t') (h1 : t' ≤ β) (F G : Matrix n n ℂ) :
    ∫ t in (0:ℝ)..β, pairv β Y F G t t' = ∫ u in (0:ℝ)..β, corr β Y F G u := by
  have hc := corr_cont hY β F G
  have a : Set.EqOn (fun t => corr β Y F G (t - t' + β)) (fun t => pairv β Y F G t t')
      (Set.uIoc 0 t') := fun t ht => by
    rw [Set.uIoc_of_le h0] at ht
    exact (pairv_lt hY β F G ht.2).symm
  have b : Set.EqOn (fun t => corr β Y F G (t - t')) (fun t => pairv β Y F G t t')
      (Set.uIoc t' β) := fun t ht => by
    rw [Set.uIoc_of_le h1] at ht
    exact (pairv_gt hY β F G ht.1).symm
  have ca : Continuous fun t => corr β Y F G (t - t' + β) := hc.comp (by fun_prop)
  have cb : Continuous fun t => corr β Y F G (t - t') := hc.comp (by fun_prop)
  have ia : IntervalIntegrable (fun t => pairv β Y F G t t') volume 0 t' :=
    (ca.intervalIntegrable _ _).congr a
  have ib : IntervalIntegrable (fun t => pairv β Y F G t t') volume t' β :=
    (cb.intervalIntegrable _ _).congr b
  rw [← intervalIntegral.integral_add_adjacent_intervals ia ib,
    ← intervalIntegral.integral_congr_ae (ae_of_all _ a),
    ← intervalIntegral.integral_congr_ae (ae_of_all _ b)]
  have e1 : ∫ t in (0:ℝ)..t', corr β Y F G (t - t' + β) = ∫ u in (β-t')..β, corr β Y F G u := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := t') (corr β Y F G) (β - t')
    rw [zero_add, show t' + (β - t') = β by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change corr β Y F G (t - t' + β) = corr β Y F G (t + (β - t'))
    congr 1; ring
  have e2 : ∫ t in t'..β, corr β Y F G (t - t') = ∫ u in (0:ℝ)..(β-t'), corr β Y F G u := by
    rw [intervalIntegral.integral_comp_sub_right (corr β Y F G) t', sub_self]
  rw [e1, e2, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

theorem anti4 {f : Fin 4 → ℝ} (h1 : f 1 < f 0) (h2 : f 2 < f 1) (h3 : f 3 < f 2) : StrictAnti f := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- order of the four insertions; first flag: t' < t -/
def perm4 : Bool → Bool → Bool → Equiv.Perm (Fin 4)
  | true, true, true => ⟨![0,1,2,3], ![0,1,2,3], by decide, by decide⟩
  | true, true, false => ⟨![0,1,3,2], ![0,1,3,2], by decide, by decide⟩
  | true, false, true => ⟨![1,0,2,3], ![1,0,2,3], by decide, by decide⟩
  | true, false, false => ⟨![1,0,3,2], ![1,0,3,2], by decide, by decide⟩
  | false, true, true => ⟨![2,3,0,1], ![2,3,0,1], by decide, by decide⟩
  | false, true, false => ⟨![3,2,0,1], ![2,3,1,0], by decide, by decide⟩
  | false, false, true => ⟨![2,3,1,0], ![3,2,0,1], by decide, by decide⟩
  | false, false, false => ⟨![3,2,1,0], ![3,2,1,0], by decide, by decide⟩

theorem perm4_anti {t t' s r : ℝ} (hn : t ≠ t') (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : |s| < |t-t'|/2) (hr : |r| < |t-t'|/2) :
    StrictAnti (![t+s, t, t'+r, t'] ∘ perm4 (decide (t' < t)) (decide (0 < s)) (decide (0 < r))) := by
  have a := abs_lt.mp hs
  have b := abs_lt.mp hr
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at a b
    rw [decide_eq_false (not_lt.mpr h.le)]
    rcases lt_or_gt_of_ne hs0 with c | c <;> rcases lt_or_gt_of_ne hr0 with e | e
    · rw [decide_eq_false (not_lt.mpr c.le), decide_eq_false (not_lt.mpr e.le)]
      exact anti4 (show t'+r < t' by linarith) (show t < t'+r by linarith) (show t+s < t by linarith)
    · rw [decide_eq_false (not_lt.mpr c.le), decide_eq_true e]
      exact anti4 (show t' < t'+r by linarith) (show t < t' by linarith) (show t+s < t by linarith)
    · rw [decide_eq_true c, decide_eq_false (not_lt.mpr e.le)]
      exact anti4 (show t'+r < t' by linarith) (show t+s < t'+r by linarith) (show t < t+s by linarith)
    · rw [decide_eq_true c, decide_eq_true e]
      exact anti4 (show t' < t'+r by linarith) (show t+s < t' by linarith) (show t < t+s by linarith)
  · rw [abs_of_pos (sub_pos.mpr h)] at a b
    rw [decide_eq_true h]
    rcases lt_or_gt_of_ne hs0 with c | c <;> rcases lt_or_gt_of_ne hr0 with e | e
    · rw [decide_eq_false (not_lt.mpr c.le), decide_eq_false (not_lt.mpr e.le)]
      exact anti4 (show t+s < t by linarith) (show t' < t+s by linarith) (show t'+r < t' by linarith)
    · rw [decide_eq_false (not_lt.mpr c.le), decide_eq_true e]
      exact anti4 (show t+s < t by linarith) (show t'+r < t+s by linarith) (show t' < t'+r by linarith)
    · rw [decide_eq_true c, decide_eq_false (not_lt.mpr e.le)]
      exact anti4 (show t < t+s by linarith) (show t' < t by linarith) (show t'+r < t' by linarith)
    · rw [decide_eq_true c, decide_eq_true e]
      exact anti4 (show t < t+s by linarith) (show t'+r < t by linarith) (show t' < t'+r by linarith)

theorem quad4_sum (hY : Herm Y) (β : ℝ) (W J W' J' : Matrix n n ℂ) (t t' : ℝ) :
    let q := fun x y => word β Y ![W, J, W', J'] (perm4 (decide (t' < t)) x y) ![t, t, t', t']
    (q false false + q false true + q true false + q true true)/4 =
      pairv β Y (sym W J) (sym W' J') t t' := by
  intro q
  unfold pairv
  by_cases h : t' < t
  · rw [if_pos h]
    simp only [q, decide_eq_true h, hz_sym hY]
    unfold word tr prodz perm4
    simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Equiv.coe_fn_mk]
    simp [Fin.succ, mul_add, add_mul, trace_add, mul_assoc]
    ring
  · rw [if_neg h]
    simp only [q, decide_eq_false h, hz_sym hY]
    unfold word tr prodz perm4
    simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Equiv.coe_fn_mk]
    simp [Fin.succ, mul_add, add_mul, trace_add, mul_assoc]
    ring

/-- **Collapse of both densities at two distinct current times.** -/
theorem four_limit (hY : Herm Y) {β : ℝ} (W J W' J' : Matrix n n ℂ) {t t' : ℝ}
    (h0 : 0 < t) (h1 : t < β) (h0' : 0 < t') (h1' : t' < β) (hn : t ≠ t') :
    Tendsto (fun h => avg2 h fun s r => circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t']) (𝓝[>] 0)
      (𝓝 (pairv β Y (sym W J) (sym W' J') t t')) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hd, hw⟩ := word_near hY β ![W, J, W', J'] ![t, t, t', t'] (half_pos hε)
  obtain ⟨C, hC0, hC⟩ := circ_bound hY (h0.trans h1) ![W, J, W', J']
  have hp : 0 < |t-t'|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  have hlim : 0 < min (min δ (|t-t'|/2)) (min (min t (β-t)) (min t' (β-t'))) := by
    simp only [lt_min_iff]
    exact ⟨⟨hd, hp⟩, ⟨h0, by linarith⟩, h0', by linarith⟩
  filter_upwards [Ioo_mem_nhdsGT hlim] with h hh
  obtain ⟨hh0, hh2⟩ := hh
  simp only [lt_min_iff] at hh2
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := hh2
  have hm : Measurable (Function.uncurry fun s r : ℝ =>
      circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t']) := by
    refine (circ_meas hY β _).comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact measurable_const.add measurable_fst
    · exact measurable_const
    · exact measurable_const.add measurable_snd
    · exact measurable_const
  let q : Bool → Bool → ℂ := fun x y =>
    word β Y ![W, J, W', J'] (perm4 (decide (t' < t)) x y) ![t, t, t', t']
  have hq : (q false false + q false true + q true false + q true true)/4 =
      pairv β Y (sym W J) (sym W' J') t t' := quad4_sum hY β W J W' J' t t'
  have near : ∀ s r : ℝ, s ≠ 0 → |s| < h → r ≠ 0 → |r| < h →
      ‖circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t'] - q (decide (0 < s)) (decide (0 < r))‖ ≤ ε/2 := by
    intro s r s0 hs r0 hr
    have a := abs_lt.mp hs
    have b := abs_lt.mp hr
    have ec : (fun i => wrap β ((![t+s, t, t'+r, t'] : Fin 4 → ℝ) i)) = ![t+s, t, t'+r, t'] := by
      funext i
      fin_cases i
      · exact wrap_self (t := t+s) (by linarith) (by linarith)
      · exact wrap_self h0.le h1
      · exact wrap_self (t := t'+r) (by linarith) (by linarith)
      · exact wrap_self h0'.le h1'
    have hc : ∀ i, |(![t+s, t, t'+r, t'] : Fin 4 → ℝ) i - (![t, t, t', t'] : Fin 4 → ℝ) i| < δ := by
      intro i
      fin_cases i
      · change |t+s-t| < δ
        rw [add_sub_cancel_left]; exact hs.trans k1
      · change |t-t| < δ
        rw [sub_self, abs_zero]; exact hd
      · change |t'+r-t'| < δ
        rw [add_sub_cancel_left]; exact hr.trans k1
      · change |t'-t'| < δ
        rw [sub_self, abs_zero]; exact hd
    have h2 := hw (perm4 (decide (t' < t)) (decide (0 < s)) (decide (0 < r))) _ hc
    rw [← tord_eq β Y _ _ (perm4_anti hn s0 r0 (hs.trans k2) (hr.trans k2))] at h2
    unfold circ
    rw [ec]
    exact h2
  rw [dist_eq_norm, ← hq]
  exact (avg2_close (ε := ε/2) (C := C) hh0 hm (fun _ _ _ _ => hC _)
    fun s s0 hs => ae_of_all _ fun r r0 hr => near s r s0 hs r0 hr).trans_lt (half_lt_self hε)

/-- **(H22) for one pair of bonds.** -/
theorem four_circle (hY : Herm Y) {β : ℝ} (hb : 0 < β) (W J W' J' : Matrix n n ℂ) :
    Tendsto (fun h => ∫ t' in (0:ℝ)..β, ∫ t in (0:ℝ)..β,
        avg2 h fun s r => circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t'])
      (𝓝[>] 0) (𝓝 (β * ∫ u in (0:ℝ)..β, corr β Y (sym W J) (sym W' J') u)) := by
  obtain ⟨C, hC0, hC⟩ := circ_bound hY hb ![W, J, W', J']
  have hne (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff, measure_singleton]
  have bd {h : ℝ} (hh : 0 < h) (t t' : ℝ) :
      ‖avg2 h fun s r => circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t']‖ ≤ C :=
    avg_bound hh fun s _ => avg_bound hh fun r _ => hC _
  have meas (h : ℝ) : Measurable (Function.uncurry fun t' t : ℝ =>
      avg2 h fun s r => circ β Y ![W, J, W', J'] ![t+s, t, t'+r, t']) := by
    refine V84T.avg_meas (X := ℝ × ℝ) h (g := fun p s => avg h fun r =>
      circ β Y ![W, J, W', J'] ![p.2+s, p.2, p.1+r, p.1]) ?_
    refine V84T.avg_meas (X := (ℝ × ℝ) × ℝ) h (g := fun p r =>
      circ β Y ![W, J, W', J'] ![p.1.2+p.2, p.1.2, p.1.1+r, p.1.1]) ?_
    refine (circ_meas hY β _).comp (measurable_pi_iff.mpr fun i => ?_)
    have x1 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.2 :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have x2 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    fin_cases i
    · exact x1.add (measurable_snd.comp measurable_fst)
    · exact x1
    · exact x2.add measurable_snd
    · exact x2
  have e : (β : ℂ) * (∫ u in (0:ℝ)..β, corr β Y (sym W J) (sym W' J') u) =
      ∫ _t' in (0:ℝ)..β, ∫ u in (0:ℝ)..β, corr β Y (sym W J) (sym W' J') u := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [e]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * |β - 0|) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun h => Measurable.aestronglyMeasurable ?_
    simp only [intervalIntegral.integral_of_le hb.le]
    exact ((meas h).stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 β))).measurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_of_all _ fun t' _ => intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => bd hh t t'
  · filter_upwards [hne β] with t' ht' hi'
    rw [Set.uIoc_of_le hb.le] at hi'
    have h1' : t' < β := lt_of_le_of_ne hi'.2 ht'
    rw [← pair_inner hY hi'.1.le hi'.2]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun h => ((meas h).comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ae_of_all _ fun t _ => bd hh t t'
    · filter_upwards [hne β, hne t'] with t h2 h3 hi
      rw [Set.uIoc_of_le hb.le] at hi
      exact four_limit hY W J W' J' hi.1 (lt_of_le_of_ne hi.2 h2) hi'.1 h1' h3

/-- Summation over all pairs of bonds gives the square of F = Σ ½{W_i,J_i}. -/
theorem four_sum (hY : Herm Y) {β : ℝ} (hb : 0 < β) {ι : Type*} [Fintype ι]
    (W J : ι → Matrix n n ℂ) :
    Tendsto (fun h => ∑ i, ∑ j, ∫ t' in (0:ℝ)..β, ∫ t in (0:ℝ)..β,
        avg2 h fun s r => circ β Y ![W i, J i, W j, J j] ![t+s, t, t'+r, t'])
      (𝓝[>] 0) (𝓝 (β * ∫ u in (0:ℝ)..β,
        corr β Y (∑ i, sym (W i) (J i)) (∑ i, sym (W i) (J i)) u)) := by
  have e : (β : ℂ) * (∫ u in (0:ℝ)..β, corr β Y (∑ i, sym (W i) (J i)) (∑ i, sym (W i) (J i)) u) =
      ∑ i, ∑ j, (β : ℂ) * ∫ u in (0:ℝ)..β, corr β Y (sym (W i) (J i)) (sym (W j) (J j)) u := by
    have hc := fun i j => (corr_cont hY β (sym (W i) (J i)) (sym (W j) (J j))).intervalIntegrable
      (μ := volume) 0 β
    simp only [← Finset.mul_sum]
    congr 1
    have h2 : ∀ i, ∑ j, ∫ u in (0:ℝ)..β, corr β Y (sym (W i) (J i)) (sym (W j) (J j)) u =
        ∫ u in (0:ℝ)..β, ∑ j, corr β Y (sym (W i) (J i)) (sym (W j) (J j)) u := fun i =>
      (intervalIntegral.integral_finset_sum fun j _ => hc i j).symm
    simp only [h2]
    rw [← intervalIntegral.integral_finset_sum fun i _ =>
      (continuous_finset_sum _ fun j _ => corr_cont hY β _ _).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change corr β Y _ _ u = ∑ i, ∑ j, corr β Y _ _ u
    unfold corr hz
    simp only [Finset.mul_sum, Finset.sum_mul, trace_sum]
    exact Finset.sum_comm
  rw [e]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => four_circle hY hb _ _ _ _

theorem corr_chi (hY : Herm Y) (β : ℝ) (F : Matrix n n ℂ) :
    ((∫ u in (0:ℝ)..β, corr β Y F F u).re) / pf β Y = chiF β Y F := by
  have h := Complex.reCLM.intervalIntegral_comp_comm
    ((corr_cont hY β F F).intervalIntegrable (μ := volume) 0 β)
  simp only [Complex.reCLM_apply] at h
  rw [← h, ← intervalIntegral.integral_div]
  unfold chiF
  refine intervalIntegral.integral_congr fun u _ => ?_
  change (corr β Y F F u).re / pf β Y = (HI.gib β Y (gexp (-u) Y * F * gexp u Y * F)).re
  unfold corr hz HI.gib
  rw [Complex.div_ofReal_re]

/-- **(H22), exact side, for the actual field, current and Hamiltonian.** -/
theorem h22_exact {L : ℕ} [NeZero L] (D : Local) (ε μ : ℝ) {β : ℝ} (hb : 0 < β)
    (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) :
    Tendsto (fun h => (∑ i, ∑ j, ∫ t' in (0:ℝ)..β, ∫ t in (0:ℝ)..β,
        avg2 h fun s r => circ β (two (Hmu D L ε μ))
          ![Wfld f d i, Je D.bF i, Wfld f d j, Je D.bF j] ![t+s, t, t'+r, t']).re /
        pf β (two (Hmu D L ε μ)))
      (𝓝[>] 0) (𝓝 (β * chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)))) := by
  have hY := two_herm (Hmu_herm D L ε μ)
  have h := four_sum hY hb (Wfld f d) (Je D.bF)
  have h' := ((Complex.continuous_re.tendsto _).comp h).div_const (pf β (two (Hmu D L ε μ)))
  rw [Complex.re_ofReal_mul, mul_div_assoc, corr_chi hY] at h'
  have e : (∑ i, sym (Wfld f d i) (Je D.bF i)) = FW D (Wfld f d) := by
    unfold FW sym
    simp [Finset.smul_sum]
  rw [e] at h'
  exact h'

end FH.V84J
#print axioms FH.V84J.four_limit
#print axioms FH.V84J.four_circle
#print axioms FH.V84J.h22_exact
