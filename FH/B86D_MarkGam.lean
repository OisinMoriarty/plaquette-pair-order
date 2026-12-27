/-
FH.B86D_MarkGam. (H13) for an abstract marked system: the tilted activity of a footprint with one marked vertex at a time in I ⊂ [1,∞).
The counting of the initial states and the pointwise estimate are those of FH.PC_A8 (`foot_total`) and FH.PC_A9 (`gam_small`).
-/
import FH.B86D_MarkTotal
open MeasureTheory FH.AR FH.PC FH.PC.A8
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace FH.B86D
local notation "er" => ENNReal.ofReal
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}

/-- sum of the marks at times in I -/
def marks (I : Set ℝ) (mk : Y.V → ℝ≥0∞) (ω : Y.Ω) : ℝ≥0∞ := ∑ k, I.indicator 1 (ω.2 k) * mk (ω.1.2.1 k)

theorem marks_meas {I : Set ℝ} (hI : MeasurableSet I) (mk : Y.V → ℝ≥0∞) : Measurable (marks I mk) := by
  refine meas_sigma fun c => ?_
  have : Measurable fun u : Fin c.1 → ℝ => ∑ k, I.indicator (1 : ℝ → ℝ≥0∞) (u k) * mk (c.2.1 k) :=
    Finset.measurable_sum _ fun k _ => ((measurable_one.indicator hI).comp (measurable_pi_apply k)).mul_const _
  exact this

theorem q_exp {q r : ℝ} (hq : 0 ≤ q) (hr : 1 ≤ r) : q * Real.exp (-(q/2 * (r - 0))) ≤ 1 := by
  have h1 : Real.exp (-(q/2 * (r - 0))) ≤ Real.exp (-(q/2)) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : q ≤ Real.exp (q/2) := by
    have := Real.add_one_le_exp (q/4)
    have h3 : Real.exp (q/2) = Real.exp (q/4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h3]; nlinarith [sq_nonneg (q/4 - 1)]
  calc _ ≤ Real.exp (q/2) * Real.exp (-(q/2)) := mul_le_mul h2 h1 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

open Classical in
theorem foot_mark {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 0 < M) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hL : Fintype.card Y.Λ ≤ 2^16)
    (h4 : (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4) (a mk : Y.V → ℝ≥0∞) (w : Y.V → ℕ)
    (mw : ∀ v, mk v ≤ w v) (hw : ∀ v, 1 + (Y.X v.1).card ≤ w v)
    (R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if PC.A8.Adm T v η then a v * w v else 0) ≤ er (q/4 * Nf η + c * T.card))
    {I : Set ℝ} (hI : MeasurableSet I) (h1I : ∀ r ∈ I, 1 ≤ r) (Z : Finset (S × Fin M)) :
    ∫⁻ ω in {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}, marks I mk ω * ((∏ k, a (ω.1.2.1 k)) * er (Real.exp (-(q * Tfail (M*τ) ω)))) ∂(Y.ref (M*τ)) ≤
      er (2 ^ (16 * Z.card) * (Real.exp (c * (τ * Z.card)) * ((3*c+1) * Z.card))) * volume I := by
  set β : ℝ := M*τ with hβ
  have hb : 0 ≤ β := by positivity
  set z := zs τ Z with hz
  set Ok : Finset (S → Option Y.Λ) := Finset.univ.filter fun η => ∀ x, (η x ≠ none → x ∈ z 0) ∧ ∀ l, η x = some l → Y.succ l = false with hOk
  -- number of initial states
  have cZ : (z 0).card ≤ Z.card := by
    refine (Finset.card_le_card_of_injOn (t := Z.image Prod.fst) id (fun x hx => ?_) fun _ _ _ _ h => h).trans Finset.card_image_le
    obtain ⟨j, h1, -⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, j), h1, rfl⟩)
  have cOk : (Ok.card : ℝ≥0∞) ≤ er (2 ^ (16 * Z.card)) := by
    have fl : (Finset.univ.filter fun l : Y.Λ => Y.succ l = false).card + 4 ≤ 2 ^ 16 := by
      have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset Y.Λ)) (p := fun l => Y.succ l = true)
      simp only [Bool.not_eq_true] at this; rw [h4, Finset.card_univ] at this; omega
    have h : Ok.card ≤ (2^16) ^ (z 0).card := by
      refine (Finset.card_le_card (t := Fintype.piFinset fun x => if x ∈ z 0 then insert none ((Finset.univ.filter fun l : Y.Λ => Y.succ l = false).image some) else {none}) fun η h => ?_).trans ?_
      · have h := (Finset.mem_filter.1 h).2
        rw [Fintype.mem_piFinset]; intro x
        cases e : η x with
        | none => split_ifs <;> simp
        | some l => rw [if_pos ((h x).1 (by rw [e]; simp))]; exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h x).2 l e⟩, rfl⟩)
      · rw [Fintype.card_piFinset]
        calc _ ≤ ∏ x : S, if x ∈ z 0 then 2^16 else 1 := Finset.prod_le_prod' fun x _ => by
              split_ifs
              · refine (Finset.card_insert_le _ _).trans ?_
                have := Finset.card_image_le (s := Finset.univ.filter fun l : Y.Λ => Y.succ l = false) (f := some); omega
              · simp
          _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have h' : (Ok.card : ℝ) ≤ 2 ^ (16 * Z.card) := by
      calc (Ok.card : ℝ) ≤ ((2^16) ^ (z 0).card : ℕ) := by exact_mod_cast h
        _ ≤ ((2^16) ^ Z.card : ℕ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) cZ
        _ = _ := by push_cast; rw [pow_mul]; norm_num
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h'
  have cZ' : ∀ s, (z s).card ≤ Z.card := fun s => by
    refine (Finset.card_le_card_of_injOn (t := Z.image Prod.fst) id (fun x hx => ?_) fun _ _ _ _ h => h).trans Finset.card_image_le
    obtain ⟨j, h1, -⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, j), h1, rfl⟩)
  have pt : ∀ ω : Y.Ω, ω.2 ∈ Simp ω.1.1 β → (Valid true ω ∧ foot τ M ω = Z) → marks I mk ω * ((∏ k, a (ω.1.2.1 k)) * er (Real.exp (-(q * Tfail β ω)))) = (if ω.1.2.2 ∈ Ok then 1 else 0) * MW q β a mk z I ω.1.1 ω.1.2.1 0 ω.1.2.2 ω.2 := fun ω hu hV => by
    obtain ⟨s1, s2⟩ := sites_foot hτ hM hu
    rw [hV.2] at s1 s2
    rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ⟨s2 x, hV.1.fail x⟩⟩), one_mul, MW_eq, Wr_eq _ _ _ _ _ hu hb fun k => ⟨fun x hx => ⟨s1 k x hx, hV.1.inp k x hx⟩, fun x hx => hV.1.off k x hx⟩]
    rfl
  calc _ ≤ ∫⁻ ω, (if ω.1.2.2 ∈ Ok then 1 else 0) * MW q β a mk z I ω.1.1 ω.1.2.1 0 ω.1.2.2 ω.2 ∂(Y.ref β) := by
        rw [← lintegral_indicator (foot_meas' τ M Z)]
        refine lintegral_mono_ae ?_
        filter_upwards [ref_simp Y β] with ω hu
        by_cases h : ω ∈ {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}
        · rw [Set.indicator_of_mem h]; exact (pt ω hu h).le
        · rw [Set.indicator_of_notMem h]; exact zero_le _
    _ = ∑' c' : Y.Disc, (if c'.2.2 ∈ Ok then 1 else 0) * ∫⁻ u in Sm c'.1 0 β, MW q β a mk z I c'.1 c'.2.1 0 c'.2.2 u := by
        unfold Sys.ref; rw [lintegral_sum_measure]
        refine tsum_congr fun c' => ?_
        rw [(FH.PA.emb_mk c' : MeasurableEmbedding (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c')).lintegral_map]
        show ∫⁻ u in Sm c'.1 0 β, (if c'.2.2 ∈ Ok then 1 else 0) * MW q β a mk z I c'.1 c'.2.1 0 c'.2.2 u = _
        exact lintegral_const_mul' _ _ (by split_ifs; exacts [ENNReal.one_ne_top, ENNReal.zero_ne_top])
    _ = ∑ η ∈ Ok, ∑' n : ℕ, ∑' v : Fin n → Y.V, ∫⁻ u in Sm n 0 β, MW q β a mk z I n v 0 η u := by
        rw [ENNReal.tsum_sigma', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun η => η ∈ Ok), Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun η => ¬ η ∈ Ok) fun η hη => ?_, add_zero]
        · exact Finset.sum_congr rfl fun η hη => tsum_congr fun v => by dsimp only; rw [if_pos hη, one_mul]
        · refine ENNReal.tsum_eq_zero.2 fun v => ?_
          dsimp only; rw [if_neg (Finset.mem_filter.1 hη).2, zero_mul]
    _ ≤ ∑ η ∈ Ok, er (Et c β z 0 * ((3*c+1) * Z.card)) * volume I := by
        refine Finset.sum_le_sum fun η hη => ENNReal.tsum_le_of_sum_range_le fun N => ?_
        have C0 : ∀ s, c * (zs τ Z s).card ≤ c * Z.card := fun s => mul_le_mul_of_nonneg_left (by exact_mod_cast cZ' s) hc
        refine (mark_total hτ Z hc hq C0 hI a mk w mw hw R N 0 le_rfl hb η).trans ?_
        refine (setLIntegral_mono' (g := fun _ => er (Et c β z 0 * ((3*c+1) * Z.card))) (measurableSet_Ioo.inter hI) fun r hr => ENNReal.ofReal_le_ofReal ?_).trans ?_
        · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have nZ : (Nf η : ℝ) ≤ Z.card := by
            have : Nf η ≤ (z 0).card := Finset.card_le_card fun x hx => (((Finset.mem_filter.1 hη).2 x).1 (Finset.mem_filter.1 hx).2)
            exact_mod_cast this.trans cZ
          have n0 : (0:ℝ) ≤ Nf η := Nat.cast_nonneg _
          have qe := q_exp hq (h1I r hr.2)
          have e0 := Real.exp_pos (-(q/2 * (r - 0)))
          have cz0 : 0 ≤ c * Z.card := by positivity
          unfold dens
          set y := Real.exp (-(q/2 * (r - 0)))
          have a1 : q * Nf η * y ≤ Nf η := by nlinarith
          have a2 : c * Z.card * (3 - 2*y) ≤ c * Z.card * 3 := mul_le_mul_of_nonneg_left (by linarith) cz0
          nlinarith
        · rw [setLIntegral_const]
          exact mul_le_mul_left' (measure_mono Set.inter_subset_right) _
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 ^ (16 * Z.card) by positivity), ← mul_assoc]
        refine mul_le_mul_right' (mul_le_mul' cOk (le_of_eq ?_)) _
        unfold Et; rw [hz, hβ, card_total hτ Z]

/-- **(H13), abstract** -/
theorem gam_mark (ne : ∀ i, (Y.X i).Nonempty) (hX : ∀ i, (Y.X i).card ≤ 2 * Y.deg i) (d1 : ∀ i, 1 ≤ Y.deg i) (hL : Fintype.card Y.Λ ≤ 2^16) (h4 : (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4)
    (sand : ∀ i, Y.deg i ≤ 2 → ∀ β α, (Y.m0 i β α ≠ 0 ∨ Y.m1 i β α ≠ 0) → (∃ x ∈ Y.X i, Y.succ (α x) = false) ∧ ∃ x ∈ Y.X i, Y.succ (β x) = false)
    {μ κ Cs τ gt q cc Λ B1 B2 : ℝ} {B : ℕ → ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ Cs) (hτ : 0 < τ) (hq : 0 ≤ q) (hcc : 0 ≤ cc) (hΛ : 0 ≤ Λ) {c c' : Y.ι → ℝ}
    (nn : ∀ i, FH.A.OpLe (locM i (Y.m0 i)) (c i) ∧ FH.A.OpLe (locM i (Y.m1 i)) (c' i))
    (h1 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 1) → ∑ i ∈ I, (c i + c' i) ≤ B1)
    (h2 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 2) → ∑ i ∈ I, (c i + c' i) ≤ B2)
    (h3 : ∀ x, ∀ d, 3 ≤ d → ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = d) → ∑ i ∈ I, (c i + c' i) ≤ B d)
    {ex : ℝ} (hex : ex = Real.exp (2 * (Λ + 2 * κ) + κ * Cs)) (p1 : 0 ≤ B1) (p2 : 0 ≤ B2)
    (c1 : 2 ^ 20 * (3*ex) * B1 + 2 ^ 40 * (3*ex) ^ 2 * B2 ≤ q/4) (c2 : ∑' d : ℕ, er (2 ^ (10 * (2 * (d + 3))) * (3*ex) ^ (d + 3) * B (d + 3)) ≤ er cc)
    (gap : ∀ l, Y.succ l = false → q + gt / 16 + (Λ + 2 * κ + κ * Cs) / τ ≤ Y.en l - μ * Y.q l)
    {M : ℕ} (hM : 0 < M) (Z : Finset (S × Fin M)) (hZ : Z.Nonempty)
    (mk : Y.V → ℝ≥0∞) (hmk : ∀ v, mk v ≤ (3 ^ Y.deg v.1 : ℕ)) {I : Set ℝ} (hI : MeasurableSet I) (h1I : ∀ r ∈ I, 1 ≤ r) :
    ∫⁻ ω, er (AR.tilt κ Cs τ gt M Z ω) * marks I mk ω ∂(nu Y μ τ M Z) ≤
      er ((3*cc+1) * Z.card * Real.exp ((16 * Real.log 2 + cc * τ - Λ) * Z.card)) * volume I := by
  classical
  have ex0 : 0 ≤ ex := by rw [hex]; exact (Real.exp_pos _).le
  have hb : 0 ≤ (M:ℝ) * τ := by positivity
  have R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v : Y.V, (if PC.A8.Adm T v η then er (PC.A8.aw Y ex v) * ((3 ^ Y.deg v.1 : ℕ) : ℝ≥0∞) else 0) ≤ er (q/4 * Nf η + cc * T.card) := fun T η => by
    have e : ∀ v : Y.V, er (PC.A8.aw Y ex v) * ((3 ^ Y.deg v.1 : ℕ) : ℝ≥0∞) = er (PC.A8.aw Y (3*ex) v) := fun v => by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by unfold aw; positivity)]
      congr 1; unfold aw; rw [mul_pow]; push_cast; ring
    simp only [e]
    refine (rate_le hL h4 (B1 := B1) (B2 := B2) (B := B) (by positivity) nn (fun d => 2 * d) hX d1 ne sand h1 h2 h3 T η).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_comm (q/4), mul_comm cc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine add_le_add (mul_le_mul_left' ?_ _) (mul_le_mul_left' c2 _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal c1
  have hw : ∀ v : Y.V, 1 + (Y.X v.1).card ≤ 3 ^ Y.deg v.1 := fun v => by
    have : ∀ n : ℕ, 1 + 2 * n ≤ 3 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    exact (Nat.add_le_add_left (hX v.1) 1).trans (this _)
  have tot := foot_mark hτ hM hq hcc hL h4 (fun v => er (aw Y ex v)) mk (fun v => 3 ^ Y.deg v.1) hmk hw R hI h1I Z
  have z1 : (1:ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.2 hZ
  have pt : ∀ ω : Y.Ω, ω.2 ∈ Simp ω.1.1 (M*τ) → Valid true ω → foot τ M ω = Z →
      er (jet μ (M*τ) ω) * er (AR.tilt κ Cs τ gt M Z ω) ≤ er (Real.exp (-(Λ * Z.card))) * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω)))) := fun ω hu hV hf => by
    have a23 := FH.PC.A23' hτ hu.2 (M := M) hX d1
    rw [hf] at a23
    set G := q + gt / 16 + (Λ + 2 * κ + κ * Cs) / τ with hG
    have gp : G * Tfail (M*τ) ω ≤ ∫ t in (0:ℝ)..(M*τ), ∑ x, (stt ω t x).elim 0 fun l => Y.en l - μ * Y.q l := by
      unfold Tfail; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hb ((nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => G * ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)) _ _)) (nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => ∑ x, (η x).elim 0 fun l => Y.en l - μ * Y.q l) _ _) fun t _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      cases e : stt ω t x with
      | none => simp
      | some l => have := gap l (stk_fail hV _ x l e); simpa using this
    have pa : 0 ≤ ∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖) := by positivity
    have ep : ∏ k, aw Y ex (ω.1.2.1 k) = (∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖)) * Real.exp ((2 * (Λ + 2 * κ) + κ * Cs) * dtot ω) := by
      unfold aw; rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_pow_eq_pow_sum, hex, ← Real.exp_nat_mul]; congr 1; unfold dtot; ring
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => by unfold aw; positivity, ← ENNReal.ofReal_mul (jet_nonneg _ _ _), ← ENNReal.ofReal_mul (by rw [ep]; positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ep]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold jet decay AR.tilt AR.kZ
    have ar : ∀ P a b c d e : ℝ, 0 ≤ P → a + b ≤ c + d + e → P * Real.exp a * Real.exp b ≤ Real.exp c * (P * Real.exp d * Real.exp e) := fun P a b c d e hP h => by
      calc _ = P * Real.exp (a + b) := by rw [Real.exp_add]; ring
        _ ≤ P * Real.exp (c + d + e) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hP
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    refine ar _ _ _ _ _ _ pa ?_
    have T0 := Tfail_nonneg hb ω
    set T := Tfail (M*τ) ω
    have ce := (Int.ceil_lt_add_one (Cs * ((dtot ω : ℝ) + T / τ))).le
    have k1 : κ * ((⌈Cs * ((dtot ω : ℝ) + T / τ)⌉ : ℝ) + Z.card) ≤ κ * (Cs * ((dtot ω : ℝ) + T / τ) + 2 * Z.card) := mul_le_mul_of_nonneg_left (by linarith) hκ
    have k2 : (Λ + 2 * κ) * Z.card ≤ (Λ + 2 * κ) * (2 * dtot ω + T / τ) := mul_le_mul_of_nonneg_left a23 (by positivity)
    have k3 : G * T = q * T + gt * T / 16 + (Λ + 2 * κ + κ * Cs) * (T / τ) := by rw [hG]; ring
    nlinarith
  have mm := marks_meas (Y := Y) hI mk
  unfold nu
  rw [lintegral_withDensity_eq_lintegral_mul _ (jet_meas μ hb).ennreal_ofReal ((tilt_meas hτ.le).ennreal_ofReal.mul mm)]
  calc _ ≤ ∫⁻ ω in {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}, er (Real.exp (-(Λ * Z.card))) * (marks I mk ω * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω))))) ∂(Y.ref (M*τ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := Y.ref (M*τ)) (foot_meas' τ M Z), ae_restrict_of_ae (ref_simp Y (M*τ))] with ω h1 h2
        have := mul_le_mul_right' (pt ω h2 h1.1 h1.2) (marks I mk ω)
        refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
        · simp only [Pi.mul_apply]; ring
        · ring
    _ = er (Real.exp (-(Λ * Z.card))) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_left' tot _
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
        have e : Real.exp ((16 * Real.log 2 + cc * τ - Λ) * Z.card) = Real.exp (-(Λ * Z.card)) * (2 ^ (16 * Z.card) * Real.exp (cc * (τ * Z.card))) := by
          rw [show (2:ℝ) ^ (16 * Z.card) = Real.exp ((16 * Z.card : ℕ) * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        rw [e]; ring

#print axioms foot_mark
#print axioms gam_mark
end FH.B86D
