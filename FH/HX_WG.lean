/-
FH.HX_WG: completeness of `L²`, a Riesz lemma, the clause `lip` of `Sob`, hence **`FHE.Sob`** outright, and **Lemma E.11** (`FHE.E_11`) outright. No axioms, no `sorry`.
-/
import FH.HX_WF
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## completeness -/
lemma nsq (v : V) : ‖v‖ ^ 2 ≤ sq v := by rw [← nE_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_nE v) 2
lemma sq_n (v : V) : sq v ≤ 3 * ‖v‖ ^ 2 := by
  have : ∀ i, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  unfold sq; rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]
lemma eL_sq (μ : Measure V) (f : V → V) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, er (‖f x‖ ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]; rfl
lemma L2v.mem {U : Set V} {F : V → V} (h : L2v U F) : MemLp F 2 (volume.restrict U) := ⟨h.1.aestronglyMeasurable, by
  have h1 : eLpNorm F 2 (volume.restrict U) ^ 2 < ⊤ := by rw [eL_sq]; exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (nsq _)).trans_lt h.2
  by_contra hc; rw [not_lt, top_le_iff] at hc; rw [hc] at h1; simp at h1⟩
lemma eL_le {U : Set V} {F : V → V} (h : L2v U F) : eLpNorm F 2 (volume.restrict U) ≤ er (Real.sqrt (en U F)) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eL_sq]
  unfold er; rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (en_nn _ _)]
  exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (nsq _)).trans (le_of_eq (en_er h))
lemma en_le_eL {U : Set V} {F : V → V} (h : L2v U F) : en U F ≤ 3 * (eLpNorm F 2 (volume.restrict U)).toReal ^ 2 := by
  have hf := h.mem.2.ne
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf, eL_sq]
  refine (le_of_eq (en_er h).symm).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  unfold er; rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (sq_n _)
theorem L2_complete {U : Set V} {F : ℕ → V → V} (hF : ∀ n, L2v U (F n)) (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, Real.sqrt (en U fun x => F n x - F m x) ≤ ε) :
    ∃ G, L2v U G ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en U fun x => F n x - G x) ≤ ε := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let f : ℕ → Lp V 2 (volume.restrict U) := fun n => (hF n).mem.toLp
  have cau : CauchySeq f := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc (ε / 2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_edist, Lp.edist_toLp_toLp]
    refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) ((eL_le ((hF n).sub (hF m))).trans (ENNReal.ofReal_le_ofReal (hN n hn m hm)))) (by linarith)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete cau
  have mg : Measurable (g : V → V) := (Lp.stronglyMeasurable g).measurable
  have Lg : L2v U g := by
    refine ⟨mg, ?_⟩
    have h1 : ∫⁻ x in U, er (‖g x‖ ^ 2) < ⊤ := by rw [← eL_sq]; exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top g)
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sq_n _)) ?_
    simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 3 by norm_num)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  refine ⟨g, Lg, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_edist, Lp.edist_def] at h
  have e : eLpNorm (⇑(f n) - ⇑g) 2 (volume.restrict U) = eLpNorm (fun x => F n x - g x) 2 (volume.restrict U) := eLpNorm_congr_ae ((hF n).mem.coeFn_toLp.sub (ae_eq_refl _))
  rw [e] at h
  refine Real.sqrt_le_iff.2 ⟨hε.le, (en_le_eL ((hF n).sub Lg)).trans ?_⟩
  have := pow_le_pow_left₀ ENNReal.toReal_nonneg h.le 2
  nlinarith
/-! ## Riesz -/
lemma en_exp {U : Set V} {J p : V → V} (h : L2v U J) (h' : L2v U p) (c : ℝ) : en U (fun x => c • J x + p x) = c ^ 2 * en U J + 2 * c * ip U J p + en U p := by
  have i1 : IntegrableOn (fun x => c ^ 2 * sq (J x) + 2 * c * dot (J x) (p x)) U := (h.isq.const_mul _).add ((h.dot h').const_mul _)
  unfold en ip; rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h.isq.const_mul _) ((h.dot h').const_mul _)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (integral_add i1 h'.isq)
  simp only [sq, dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma lin_zero {x E : ℝ} (hE : 0 ≤ E) (h : ∀ c : ℝ, 0 ≤ 2 * c * x + c ^ 2 * E) : x = 0 := by
  have := h (-x / (E + 1))
  have e : 2 * (-x / (E + 1)) * x + (-x / (E + 1)) ^ 2 * E = -(x ^ 2 * (E + 2)) / (E + 1) ^ 2 := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at this
  have h2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hE]
  exact pow_eq_zero_iff two_ne_zero |>.1 h2
/-- a bounded functional on a space of fields is represented by a limit of these fields -/
theorem riesz {U : Set V} {S : Set ((V → V) × ℝ)} {C : ℝ} (hC : 0 ≤ C) (hne : S.Nonempty) (hL : ∀ s ∈ S, L2v U s.1)
    (hS : ∀ s ∈ S, ∀ t ∈ S, ∀ c : ℝ, ((fun x => c • s.1 x + t.1 x), c * s.2 + t.2) ∈ S) (hb : ∀ s ∈ S, |s.2| ≤ C * Real.sqrt (en U s.1)) :
    ∃ P, L2v U P ∧ (∀ s ∈ S, ip U P s.1 = s.2) ∧ Real.sqrt (en U P) ≤ C ∧ ∃ s : ℕ → (V → V) × ℝ, (∀ n, s n ∈ S) ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en U fun x => (s n).1 x - P x) ≤ ε := by
  let I : (V → V) × ℝ → ℝ := fun s => en U s.1 - 2 * s.2
  have Ib : ∀ s ∈ S, -C ^ 2 ≤ I s := fun s hs => by
    have h1 := (le_abs_self _).trans (hb s hs)
    have h2 := Real.sq_sqrt (en_nn U s.1)
    simp only [I]; nlinarith [sq_nonneg (Real.sqrt (en U s.1) - C)]
  have bb : BddBelow (I '' S) := ⟨-C ^ 2, by rintro _ ⟨s, hs, rfl⟩; exact Ib s hs⟩
  set m := sInf (I '' S) with hm
  have hmI : ∀ s ∈ S, m ≤ I s := fun s hs => csInf_le bb ⟨s, hs, rfl⟩
  have ex : ∀ n : ℕ, ∃ s ∈ S, I s < m + 1 / (n + 1) := fun n => by
    obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image I) (show sInf (I '' S) < m + 1 / (n + 1) by linarith [show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity, hm])
    exact ⟨s, hs, h⟩
  choose s hs hsI using ex
  have zero : ((fun _ => 0 : V → V), (0:ℝ)) ∈ S := by
    obtain ⟨t, ht⟩ := hne
    have := hS t ht t ht (-1); simpa using this
  have par : ∀ a ∈ S, ∀ b ∈ S, en U (fun x => a.1 x - b.1 x) ≤ 2 * (I a + I b) - 4 * m := fun a ha b hb' => by
    have h1 := hS a ha b hb' 1
    have h2 := hS _ h1 _ zero (1/2)
    have h3 := hmI _ h2
    simp only [I, add_zero, one_smul, one_mul] at h3
    have e1 : en U (fun x => (1/2:ℝ) • (a.1 x + b.1 x)) = 1/4 * (en U a.1 + 2 * ip U a.1 b.1 + en U b.1) := by
      have h4 := en_exp (hL a ha) (hL b hb') 1
      simp only [one_smul] at h4
      have h5 : en U (fun x => (1/2:ℝ) • (a.1 x + b.1 x)) = (1/2) ^ 2 * en U (fun x => a.1 x + b.1 x) := by unfold en; rw [← integral_const_mul]; simp only [sq_smul]
      rw [h5, h4]; ring
    have e2 : en U (fun x => a.1 x - b.1 x) = en U a.1 - 2 * ip U a.1 b.1 + en U b.1 := by
      have h4 := en_exp (hL b hb') (hL a ha) (-1)
      have : (fun x => (-1:ℝ) • b.1 x + a.1 x) = fun x => a.1 x - b.1 x := by funext x; rw [neg_one_smul]; exact neg_add_eq_sub _ _
      rw [this, ip_comm] at h4; rw [h4]; ring
    rw [e1] at h3; rw [e2]; simp only [I]; linarith
  have dec : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (1:ℝ) / (n + 1) ≤ ε := fun ε hε => by
    have t : Tendsto (fun n : ℕ => (1:ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hε)); exact ⟨N, fun n hn => (hN n hn).le⟩
  obtain ⟨P, LP, hP⟩ := L2_complete (fun n => hL _ (hs n)) (fun ε hε => by
    obtain ⟨N, hN⟩ := dec (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun n hn k hk => Real.sqrt_le_iff.2 ⟨hε.le, (par _ (hs n) _ (hs k)).trans ?_⟩⟩
    linarith [hsI n, hsI k, hN n hn, hN k hk])
  have lim : ∀ t, L2v U t → Tendsto (fun n => ip U (s n).1 t) atTop (𝓝 (ip U P t)) := fun t ht => by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hP (ε / (2 * (Real.sqrt (en U t) + 1))) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := cs ((hL _ (hs n)).sub LP) ht
    have e : ip U (fun x => (s n).1 x - P x) t = ip U (s n).1 t - ip U P t := by rw [ip_comm, ip_sub ht (hL _ (hs n)) LP, ip_comm, ip_comm U t P]
    rw [Real.dist_eq, ← e]
    calc _ ≤ _ := h1
      _ ≤ ε / (2 * (Real.sqrt (en U t) + 1)) * (Real.sqrt (en U t) + 1) := by gcongr; exact hN n hn; linarith
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have rep : ∀ t ∈ S, ip U P t.1 = t.2 := fun t ht => by
    refine sub_eq_zero.1 (lin_zero (en_nn U t.1) fun c => ?_)
    have h1 : ∀ n : ℕ, -(1 / ((n:ℝ) + 1)) ≤ 2 * c * (ip U (s n).1 t.1 - t.2) + c ^ 2 * en U t.1 := fun n => by
      have h := hmI _ (hS t ht _ (hs n) c)
      simp only [I] at h
      rw [en_exp (hL t ht) (hL _ (hs n)), ip_comm] at h
      have := hsI n; simp only [I] at this; nlinarith
    have t1 : Tendsto (fun n : ℕ => -((1:ℝ) / (n + 1))) atTop (𝓝 0) := by
      have t : Tendsto (fun n : ℕ => (1:ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using t.neg
    exact le_of_tendsto_of_tendsto' t1 ((((lim t.1 (hL t ht)).sub_const t.2).const_mul (2 * c)).add_const _) h1
  refine ⟨P, LP, rep, ?_, s, hs, hP⟩
  have ePP : ip U P P = en U P := by unfold ip en; simp only [dot, sq, pow_two]
  have key : ∀ ε > 0, Real.sqrt (en U P) ^ 2 ≤ C * Real.sqrt (en U P) + ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hP (ε / (2 * (C + 1))) (by positivity)
    obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 (lim P LP) (ε / 2) (by positivity)
    set n := max N N'
    have a := hN n (le_max_left _ _); have b := hN' n (le_max_right _ _)
    have c := hb _ (hs n)
    rw [← rep _ (hs n), ip_comm] at c
    have d := en_tri LP ((hL _ (hs n)).sub LP)
    simp only [add_sub_cancel] at d
    rw [Real.dist_eq, ePP] at b
    rw [Real.sq_sqrt (en_nn _ _)]
    have a' : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := (abs_lt.1 b).1; have := (abs_le.1 c).2
    nlinarith [mul_le_mul_of_nonneg_left (d.trans (add_le_add_left a _)) hC]
  have k2 := le_of_forall_pos_le_add key
  by_contra hc; push_neg at hc
  nlinarith [Real.sqrt_nonneg (en U P)]

/-! ## closedness -/
lemma sL {w : V → ℝ} (hw : L2s Q w) : L2v Q fun x => w x • (Pi.single 0 1 : V) := by
  refine ⟨hw.1.smul_const _, lt_of_eq_of_lt (lintegral_congr fun x => ?_) hw.2⟩
  congr 1; simp [sq, Fin.sum_univ_three]
lemma sL_en (w : V → ℝ) : en Q (fun x => w x • (Pi.single 0 1 : V)) = ∫ x in Q, w x ^ 2 := by unfold en; congr 1; funext x; simp [sq, Fin.sum_univ_three]
theorem L2s_complete {F : ℕ → V → ℝ} (hF : ∀ n, L2s Q (F n)) (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, Real.sqrt (∫ x in Q, (F n x - F m x) ^ 2) ≤ ε) :
    ∃ G, L2s Q G ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (∫ x in Q, (F n x - G x) ^ 2) ≤ ε := by
  obtain ⟨G, LG, hG⟩ := L2_complete (fun n => sL (hF n)) (fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    simp only [← sub_smul]; rw [sL_en]; exact hN n hn m hm)
  refine ⟨fun x => G x 0, LG.comp 0, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hG ε hε
  refine ⟨N, fun n hn => le_trans (Real.sqrt_le_sqrt ?_) (hN n hn)⟩
  refine integral_mono ((hF n).add ((LG.comp 0).smul (-1)) |> fun h => by simpa [sub_eq_add_neg] using h.isq) ((sL (hF n)).sub LG).isq fun x => ?_
  have := Finset.single_le_sum (f := fun i => ((F n x • (Pi.single 0 1 : V) - G x) i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  simpa using this
/-- `H¹(Q)` is closed -/
lemma W12_closed {u : ℕ → V → ℝ} {p : ℕ → V → V} (h : ∀ n, W12 Q (u n) (p n)) {w : V → ℝ} {P : V → V} (hw : L2s Q w) (hP : L2v Q P)
    (c1 : ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (∫ x in Q, (u n x - w x) ^ 2) ≤ ε) (c2 : ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en Q fun x => p n x - P x) ≤ ε) : W12 Q w P := by
  refine ⟨hw, hP, fun η hη i => ?_⟩
  have g1 := L2s_cont (grad_cont hη.1 i); have g2 := L2s_cont hη.1.continuous
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  set A := Real.sqrt (∫ x in Q, grad η x i ^ 2) with hA; set B := Real.sqrt (∫ x in Q, η x ^ 2) with hB
  have A0 : 0 ≤ A := Real.sqrt_nonneg _; have B0 : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨N, hN⟩ := c1 (ε / (A + B + 1)) (by positivity)
  obtain ⟨N', hN'⟩ := c2 (ε / (A + B + 1)) (by positivity)
  set n := max N N'
  have a := hN n (le_max_left _ _); have b := hN' n (le_max_right _ _)
  have ls : L2s Q fun x => u n x - w x := by simpa [sub_eq_add_neg] using (h n).fn.add (hw.smul (-1))
  have lv := ((h n).gr.sub hP)
  have x1 := css ls g1; have x2 := css (lv.comp i) g2
  have e1 : ∫ x in Q, (u n x - w x) * grad η x i = (∫ x in Q, u n x * grad η x i) - ∫ x in Q, w x * grad η x i := by simp only [sub_mul]; exact integral_sub ((h n).fn.mul g1) (hw.mul g1)
  have e2 : ∫ x in Q, (p n x - P x) i * η x = (∫ x in Q, p n x i * η x) - ∫ x in Q, P x i * η x := by simp only [Pi.sub_apply, sub_mul]; exact integral_sub (((h n).gr.comp i).mul g2) ((hP.comp i).mul g2)
  have b' : Real.sqrt (∫ x in Q, (p n x - P x) i ^ 2) ≤ ε / (A + B + 1) := le_trans (Real.sqrt_le_sqrt (integral_mono (lv.comp i).isq lv.isq fun x =>
    Finset.single_le_sum (f := fun i => ((p n x - P x) i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) b
  rw [e1] at x1; rw [e2] at x2
  have hw := (h n).weak η hη i
  have x1' := x1.trans (mul_le_mul_of_nonneg_right a A0)
  have x2' := x2.trans (mul_le_mul_of_nonneg_right b' B0)
  have fin : ε / (A + B + 1) * A + ε / (A + B + 1) * B ≤ ε := by
    rw [← mul_add]
    calc _ ≤ ε / (A + B + 1) * (A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε := by field_simp
  rw [abs_le] at x1' x2' ⊢
  constructor <;> linarith [x1'.1, x1'.2, x2'.1, x2'.2]

/-! ## Lemma E.11 -/
lemma W12_one : W12 Q one fun _ => 0 := by
  have h := sob_smW one contDiff_const
  have e : grad one = fun _ => 0 := by funext x i; unfold grad one; simp
  rwa [e] at h
lemma W12.shift {u p} (h : W12 Q u p) (c : ℝ) : W12 Q (fun x => u x - c) p := by
  have := h.sub (W12_one.smul c); simpa [one] using this
lemma mean0 {u p} (h : W12 Q u p) : ∫ x in Q, (u x - ∫ y in Q, u y) = 0 := by
  rw [integral_sub (L2s_int h.fn) (integrableOn_const volQ_lt.ne), setIntegral_const, volQ1, one_smul, sub_self]
lemma h1_CP {u p} (h : W12 Q u p) (h0 : ∫ x in Q, u x = 0) : h1 u p ≤ CP * Real.sqrt (en Q p) := by
  unfold h1 CP; rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by have := sob_poin u p h h0; linarith)
theorem E_11_proof : E_11 := by
  intro ℓ₀ N hℓ h1'
  have CP0 : 0 ≤ CP := Real.sqrt_nonneg _
  have hC : 0 ≤ CP * N := mul_nonneg CP0 hℓ.nn
  have sh : ∀ {u p}, W12 Q u p → ∀ c, ℓ₀ (fun x => u x - c) = ℓ₀ u := fun {u p} h c => by
    have := hℓ.sub' h (W12_one.smul c)
    rw [hℓ.smul c _ _ W12_one, h1', mul_zero, sub_zero] at this
    simpa [one] using this
  obtain ⟨P, LP, rep, nP, s, hs, hsP⟩ := riesz (U := Q) (S := {s | ∃ u, W12 Q u s.1 ∧ ℓ₀ u = s.2}) hC ⟨(fun _ => 0, ℓ₀ one), one, W12_one, rfl⟩ (fun s ⟨u, h, _⟩ => h.gr)
    (fun s ⟨u, h, e⟩ t ⟨v, h', e'⟩ c => ⟨fun x => c * u x + v x, (h.smul c).add h', by
      show ℓ₀ (fun x => c * u x + v x) = c * s.2 + t.2
      rw [hℓ.add _ _ _ _ (h.smul c) h', hℓ.smul c _ _ h, e, e']⟩)
    (fun s ⟨u, h, e⟩ => by
      rw [← e, ← sh h (∫ y in Q, u y), mul_comm CP N, mul_assoc]
      exact (hℓ.bd _ _ (h.shift _)).trans (mul_le_mul_of_nonneg_left (h1_CP (h.shift _) (mean0 h)) hℓ.nn))
  choose u hu eu using hs
  let v : ℕ → V → ℝ := fun n x => u n x - ∫ y in Q, u n y
  have hv : ∀ n, W12 Q (v n) (s n).1 := fun n => (hu n).shift _
  have vd : ∀ n m, Real.sqrt (∫ x in Q, (v n x - v m x) ^ 2) ≤ CP * Real.sqrt (en Q fun x => (s n).1 x - (s m).1 x) := fun n m => by
    have hd := (hv n).sub (hv m)
    refine (sc_h1 _ _).trans (h1_CP hd ?_)
    rw [integral_sub (L2s_int (hv n).fn) (L2s_int (hv m).fn), mean0 (hu n), mean0 (hu m), sub_zero]
  obtain ⟨w, Lw, hw⟩ := L2s_complete (fun n => (hv n).fn) (fun ε hε => by
    obtain ⟨K, hK⟩ := hsP (ε / (2 * (CP + 1))) (by positivity)
    refine ⟨K, fun n hn m hm => (vd n m).trans ?_⟩
    have t := en_tri ((hu n).gr.sub LP) (((hu m).gr.sub LP).smul (-1))
    have e : (fun x => ((s n).1 x - P x) + (-1:ℝ) • ((s m).1 x - P x)) = fun x => (s n).1 x - (s m).1 x := by funext x i; simp
    have e2 : en Q (fun x => (-1:ℝ) • ((s m).1 x - P x)) = en Q fun x => (s m).1 x - P x := by unfold en; simp only [sq_smul]; simp
    rw [e, e2] at t
    calc _ ≤ CP * (ε / (2 * (CP + 1)) + ε / (2 * (CP + 1))) := mul_le_mul_of_nonneg_left (t.trans (add_le_add (hK n hn) (hK m hm))) CP0
      _ ≤ (CP + 1) * (ε / (2 * (CP + 1)) + ε / (2 * (CP + 1))) := by gcongr; linarith
      _ = ε := by field_simp; ring)
  have W := W12_closed hv Lw LP hw hsP
  refine ⟨w, P, W, fun f g hf => rep (g, ℓ₀ f) ⟨f, hf, rfl⟩, nP, fun w' p' hw' h' => ?_⟩
  have hd := hw'.sub W
  have z : en Q (fun x => p' x - P x) = 0 := by
    have a := h' _ _ hd; have b := rep (_, ℓ₀ _) ⟨_, hd, rfl⟩
    have e : en Q (fun x => p' x - P x) = ip Q (fun x => p' x - P x) (fun x => p' x - P x) := by unfold ip en; simp only [dot, sq, pow_two]
    rw [e, ip_comm, ip_sub hd.gr hw'.gr LP, ip_comm, a, ip_comm, b, sub_self]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nn _) hd.gr.isq).1 z
  filter_upwards [h0] with x hx
  have : sq (p' x - P x) = 0 := hx
  funext i
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 this i (Finset.mem_univ i)
  have h4 : (p' x - P x) i = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
  simp only [Pi.sub_apply] at h4; linarith

/-! ## Lipschitz functions -/
/-- a larger cube -/
def Q2 : Set V := {x | ∀ i, -1 < x i ∧ x i < 2}
lemma Q2_meas : MeasurableSet Q2 := by
  unfold Q2; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
lemma Q2_fin : volume Q2 < ⊤ := by
  have : Q2 ⊆ Set.Icc (fun _ => -1 : V) (fun _ => 2) := fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩
  exact (measure_mono this).trans_lt isCompact_Icc.measure_lt_top
lemma Q_Q2 : Q ⊆ Q2 := fun x hx i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
lemma Q2_ball {x : V} (hx : x ∈ Q) {r : ℝ} (hr : r ≤ 1) : Metric.closedBall x r ⊆ Q2 := fun y hy i => by
  have := (norm_le_pi_norm (y - x) i).trans (by simpa [dist_eq_norm] using hy)
  rw [Real.norm_eq_abs, abs_le] at this
  have h := hx i; simp only [Pi.sub_apply] at this
  constructor <;> linarith [this.1, this.2]
lemma mo_weak2 {ψ : V → ℝ} {r : ℝ} (K : Kr ψ r) {U : Set V} (mU : MeasurableSet U) {u : V → ℝ} {p : V → V} (hu : LocallyIntegrable u) (hw : ∀ η, Test U η → ∀ i, ∫ x in U, u x * grad η x i = - ∫ x in U, p x i * η x)
    {x : V} (hx : Metric.closedBall x r ⊆ U) (i : Fin 3) : grad (mo ψ u) x i = mo ψ (U.indicator fun y => p y i) x := by
  have T := K.refl_test x hx
  have h := hw _ T i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [test_grad_out T hy, mul_zero], ← integral_indicator mU] at h
  simp only [K.refl_grad, mul_neg, integral_neg, neg_inj] at h
  rw [mo_grad K hu, h]; unfold mo
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ U <;> simp [ht]
lemma lip_grad {f : V → ℝ} {L : ℝ} (hf : Lip f L) (x : V) (i : Fin 3) : |grad f x i| ≤ 2 * L := by
  have hL := hf.nn
  have h : LipschitzWith (Real.toNNReal (2 * L)) f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
    refine (hf x y).trans ?_
    rw [mul_comm 2 L, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hL
    unfold nE; refine Real.sqrt_le_iff.2 ⟨by positivity, (sq_n _).trans ?_⟩
    nlinarith [sq_nonneg ‖x - y‖]
  have h1 := (fderiv ℝ f x).le_opNorm (Pi.single i 1)
  have h2 := norm_fderiv_le_of_lipschitz ℝ h (x₀ := x)
  rw [Real.coe_toNNReal _ (by linarith)] at h2
  have h3 : ‖(Pi.single i 1 : V)‖ = 1 := by rw [Pi.norm_single]; simp
  rw [h3, mul_one] at h1; exact h1.trans h2
lemma mo_lip {ψ : V → ℝ} {r : ℝ} (K : Kr ψ r) {φ : V → ℝ} {L : ℝ} (h : Lip φ L) : Lip (mo ψ φ) L := fun x y => by
  have ic : ∀ x, Integrable fun t => φ (x - t) * ψ t := fun x => (((h.cont.comp (continuous_const.sub continuous_id)).mul K.sm.continuous).integrable_of_hasCompactSupport K.cs.mul_left)
  rw [mo_swap, mo_swap, ← integral_sub (ic x) (ic y), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((K.sm.continuous.integrable_of_hasCompactSupport K.cs).const_mul (L * nE (x - y))) (Eventually.of_forall fun t => ?_)).trans (by rw [integral_const_mul, K.one, mul_one])
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (K.nn t), Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (K.nn t)
  have := h (x - t) (y - t); rwa [show x - t - (y - t) = x - y by abel] at this
lemma mo_sup {ψ : V → ℝ} {r : ℝ} (K : Kr ψ r) (hr : 0 < r) {φ : V → ℝ} {L : ℝ} (h : Lip φ L) (x : V) : |mo ψ φ x - φ x| ≤ L * (2 * r) := by
  refine mo_close K h.cont.locallyIntegrable fun y hy => (h y x).trans (mul_le_mul_of_nonneg_left ?_ h.nn)
  unfold nE; refine Real.sqrt_le_iff.2 ⟨by positivity, (sq_n _).trans ?_⟩
  rw [norm_sub_rev]; nlinarith [norm_nonneg (x - y)]
/-- test vector fields -/
def Tv (U : Set V) (η : V → V) : Prop := ∀ i, Test U fun x => η x i
lemma Test.lin {U : Set V} {f g : V → ℝ} (hf : Test U f) (hg : Test U g) (c : ℝ) : Test U fun x => c * f x + g x := by
  have s : tsupport (fun x => c * f x + g x) ⊆ tsupport f ∪ tsupport g := closure_minimal (fun x hx => by
    by_contra hc; rw [Set.mem_union, not_or] at hc
    exact hx (by simp only [image_eq_zero_of_notMem_tsupport hc.1, image_eq_zero_of_notMem_tsupport hc.2]; ring)) ((isClosed_tsupport f).union (isClosed_tsupport g))
  exact ⟨(contDiff_const.mul hf.1).add hg.1, HasCompactSupport.of_support_subset_isCompact (hf.2.1.isCompact.union hg.2.1.isCompact) ((subset_tsupport _).trans s), s.trans (Set.union_subset hf.2.2 hg.2.2)⟩
lemma grad_lin {f g : V → ℝ} (hf : Smooth f) (hg : Smooth g) (c : ℝ) (x : V) (i : Fin 3) : grad (fun x => c * f x + g x) x i = c * grad f x i + grad g x i := by
  have h := (((hf.differentiable (by simp)) x).hasFDerivAt.const_mul c).add ((hg.differentiable (by simp)) x).hasFDerivAt
  unfold grad; rw [show (fun x => c * f x + g x) = (fun x => c * f x) + g from rfl, h.fderiv]; rfl
/-- weak gradient of a Lipschitz function on `Q2` -/
lemma lip_weak {φ : V → ℝ} {L : ℝ} (h : Lip φ L) : ∃ p, L2v Q2 p ∧ ∀ η, Test Q2 η → ∀ i, ∫ x in Q2, φ x * grad η x i = - ∫ x in Q2, p x i * η x := by
  have hL := h.nn
  have iT : ∀ {f g : V → ℝ}, Continuous f → Continuous g → HasCompactSupport g → IntegrableOn (fun x => f x * g x) Q2 := fun hf hg hc => ((hf.mul hg).integrable_of_hasCompactSupport hc.mul_left).integrableOn
  let dv : (V → V) → ℝ := fun η => -∑ i, ∫ x in Q2, φ x * grad (fun x => η x i) x i
  have TL : ∀ η, Tv Q2 η → L2v Q2 η := fun η hη => by
    have c : Continuous η := continuous_pi fun i => (hη i).1.continuous
    have hs : HasCompactSupport fun x => sq (η x) := by
      have : (fun x => sq (η x)) = fun x => η x 0 * η x 0 + η x 1 * η x 1 + η x 2 * η x 2 := by funext x; simp [sq, Fin.sum_univ_three]; ring
      rw [this]; exact (((hη 0).2.1.mul_left).add (hη 1).2.1.mul_left).add (hη 2).2.1.mul_left
    exact L2v.of_int c.measurable ((sq_cont.comp c).integrable_of_hasCompactSupport hs).integrableOn
  set C := Real.sqrt (3 * (2 * L) ^ 2 * volume.real Q2) with hC
  have bd : ∀ η, Tv Q2 η → |dv η| ≤ C * Real.sqrt (en Q2 η) := fun η hη => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set A := ∑ i, ∫ x in Q2, |grad (fun x => η x i) x i| with hA
    have A0 : 0 ≤ A := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _
    have r0 : 0 < ε / (2 * (L + 1) * (A + 1)) := by positivity
    obtain ⟨ψ, K⟩ := Kr.ex r0
    have sf := mo_smooth K h.cont.locallyIntegrable
    have lf := mo_lip K h
    have gL : L2v Q2 (grad (mo ψ φ)) := by
      refine L2v.of_int (grad_cont' sf).measurable (Integrable.mono' (integrableOn_const (C := 3 * (2 * L) ^ 2) Q2_fin.ne) (msq (grad_cont' sf).measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
      rw [Real.norm_of_nonneg (sq_nn _)]; unfold sq; rw [Fin.sum_univ_three]
      have : ∀ i, grad (mo ψ φ) x i ^ 2 ≤ (2 * L) ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (lip_grad lf x i) 2
      linarith [this 0, this 1, this 2]
    have gB : Real.sqrt (en Q2 (grad (mo ψ φ))) ≤ C := by
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ ∫ x in Q2, 3 * (2 * L) ^ 2 := by
            refine integral_mono gL.isq (integrableOn_const Q2_fin.ne) fun x => ?_
            show sq _ ≤ _
            unfold sq; rw [Fin.sum_univ_three]
            have : ∀ i, grad (mo ψ φ) x i ^ 2 ≤ (2 * L) ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (lip_grad lf x i) 2
            linarith [this 0, this 1, this 2]
        _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring
    have e1 : -∑ i, ∫ x in Q2, mo ψ φ x * grad (fun x => η x i) x i = ip Q2 (grad (mo ψ φ)) η := by
      rw [Finset.sum_congr rfl fun i _ => ibp sf (hη i) i, Finset.sum_neg_distrib, neg_neg]
      unfold ip dot; exact (integral_finset_sum _ fun i _ => iT (grad_cont sf i) (hη i).1.continuous (hη i).2.1).symm
    have e2 : |dv η - ip Q2 (grad (mo ψ φ)) η| ≤ ε := by
      rw [← e1]; simp only [dv]
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i, L * (2 * (ε / (2 * (L + 1) * (A + 1)))) * ∫ x in Q2, |grad (fun x => η x i) x i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            have cg := grad_cont (hη i).1 i; have hg := test_grad_cs (hη i) i
            rw [← integral_sub (iT sf.continuous cg hg) (iT h.cont cg hg), ← integral_const_mul, ← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (((cg.abs.integrable_of_hasCompactSupport (hg.comp_left (g := fun t => |t|) abs_zero)).integrableOn).const_mul _) (Eventually.of_forall fun x => ?_)
            rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (mo_sup K r0 h x) (abs_nonneg _)
        _ = ε * ((L / (L + 1)) * (A / (A + 1))) := by rw [← Finset.mul_sum, ← hA]; field_simp
        _ ≤ ε * (1 * 1) := by
            gcongr
            · rw [div_le_one (by positivity)]; linarith
            · rw [div_le_one (by positivity)]; linarith
        _ = ε := by ring
    have e3 := (cs gL (TL η hη)).trans (mul_le_mul_of_nonneg_right gB (Real.sqrt_nonneg _))
    calc |dv η| = |(dv η - ip Q2 (grad (mo ψ φ)) η) + ip Q2 (grad (mo ψ φ)) η| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have zT : Test Q2 fun _ => (0:ℝ) := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  obtain ⟨P, LP, rep, _⟩ := riesz (U := Q2) (S := {s | Tv Q2 s.1 ∧ s.2 = dv s.1}) (Real.sqrt_nonneg _) ⟨((fun _ _ => 0), dv fun _ _ => 0), fun i => zT, rfl⟩ (fun s hs => TL _ hs.1)
    (fun s hs t ht c => ⟨fun i => (hs.1 i).lin (ht.1 i) c, by
      show c * s.2 + t.2 = -∑ i, ∫ x in Q2, φ x * grad (fun x => c * s.1 x i + t.1 x i) x i
      rw [hs.2, ht.2]; simp only [dv]
      rw [mul_neg, ← neg_add, Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul, ← integral_add ((iT h.cont (grad_cont (hs.1 i).1 i) (test_grad_cs (hs.1 i) i)).const_mul c) (iT h.cont (grad_cont (ht.1 i).1 i) (test_grad_cs (ht.1 i) i))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [grad_lin (hs.1 i).1 (ht.1 i).1 c x i]; ring⟩) (fun s hs => by rw [hs.2]; exact bd _ hs.1)
  refine ⟨P, LP, fun η hη i => ?_⟩
  have T : Tv Q2 fun x => Pi.single i (η x) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hη
    · simpa [hj] using zT
  have := rep ((fun x => Pi.single i (η x)), dv fun x => Pi.single i (η x)) ⟨T, rfl⟩
  have e1 : ip Q2 P (fun x => Pi.single i (η x)) = ∫ x in Q2, P x i * η x := by
    unfold ip dot; congr 1; funext x
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have e2 : dv (fun x => Pi.single i (η x)) = -∫ x in Q2, φ x * grad η x i := by
    simp only [dv]; congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by
      have : (fun x => (Pi.single i (η x) : V) j) = fun _ => 0 := by funext x; simp [hj]
      simp [this, grad]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  simp only at this
  rw [e1, e2] at this; rw [this, neg_neg]
/-- clause `lip` -/
theorem sob_lip (φ : V → ℝ) (L : ℝ) (h : Lip φ L) : ∃ p, W12 Q φ p ∧ ∀ ε > 0, ∃ f, Smooth f ∧ Lip f L ∧ (∀ x, |f x - φ x| ≤ ε) ∧ h1 (fun x => f x - φ x) (fun x => grad f x - p x) < ε := by
  obtain ⟨p, Lp, hp⟩ := lip_weak h
  have hL := h.nn
  have LpQ : L2v Q p := ⟨Lp.1, (lintegral_mono_set Q_Q2).trans_lt Lp.2⟩
  have W : W12 Q φ p := ⟨L2s_cont h.cont, LpQ, fun η hη i => by
    have := hp η ⟨hη.1, hη.2.1, hη.2.2.trans Q_Q2⟩ i
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_grad_out hη (fun h => hx (Q_Q2 h)), mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_out hη (fun h => hx (Q_Q2 h)), mul_zero] ] at this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_grad_out hη hx, mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [test_out hη hx, mul_zero] ]
    exact this⟩
  refine ⟨p, W, fun ε hε => ?_⟩
  have mw : ∀ i, Measurable (Q2.indicator fun y => p y i) := fun i => ((measurable_pi_apply i).comp Lp.1).indicator Q2_meas
  have nw : ∀ i, N2 Set.univ (Q2.indicator fun y => p y i) < ⊤ := fun i => by
    refine lt_of_eq_of_lt ?_ (Lp.comp i).2
    unfold N2; rw [Measure.restrict_univ, ← lintegral_indicator Q2_meas]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Q2 <;> simp [hx, er]
  have hε' : er (ε ^ 2 / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have := fun i => mo_conv (mw i) (nw i) meas_Q volQ_lt.ne hε'
  choose R d1 d2 using this
  set r := min (min 1 (ε / (6 * (L + 1)))) (Finset.univ.inf' Finset.univ_nonempty R) with hr
  have r0 : 0 < r := lt_min (lt_min one_pos (by positivity)) ((Finset.lt_inf'_iff _).2 fun i _ => d1 i)
  obtain ⟨ψ, K⟩ := Kr.ex r0
  have sf := mo_smooth K h.cont.locallyIntegrable
  have cl : ∀ x, |mo ψ φ x - φ x| ≤ ε / 3 := fun x => (mo_sup K r0 h x).trans (by
    have : r ≤ ε / (6 * (L + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    calc _ ≤ (L + 1) * (2 * (ε / (6 * (L + 1)))) := by gcongr; linarith
      _ = _ := by field_simp; ring)
  refine ⟨mo ψ φ, sf, mo_lip K h, fun x => (cl x).trans (by linarith), h1_small ((L2s_cont sf.continuous).add (W.fn.smul (-1)) |> fun h => by simpa [sub_eq_add_neg] using h) ((L2v_cont (grad_cont' sf)).sub LpQ) hε ?_ fun i => ?_⟩
  · refine (N2_const meas_Q fun x _ => cl x).trans ?_
    have v : volume Q = 1 := by have := volQ1; rw [Measure.real] at this; exact (ENNReal.toReal_eq_one_iff _).1 this
    rw [v, mul_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_pos_of_pos hε])
  · refine le_trans (le_of_eq (setLIntegral_congr_fun meas_Q fun x hx => ?_)) (d2 i r ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))) ψ K)
    simp only [Set.indicator_of_mem (Q_Q2 hx), Pi.sub_apply]
    rw [mo_weak2 K Q2_meas h.cont.locallyIntegrable hp (Q2_ball hx ((min_le_left _ _).trans (min_le_left _ _)))]
/-- **all clauses of `Sob`** -/
theorem Sob_proof : Sob := ⟨sob_uniq, sob_smW, sob_dens, sob_trace, sob_poin, sob_lip⟩
end FHE
#print axioms FHE.E_11_proof
#print axioms FHE.Sob_proof
