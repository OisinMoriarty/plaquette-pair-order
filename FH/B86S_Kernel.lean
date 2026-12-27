/-
FH.B86S_Kernel. The clock of the crude kernel (C2) at rate zero: the number of free interior events with time in a set I
has integral at most exp(C s³) |I|. The marks have no event of the ordinary kind and the exterior is not interior.
-/
import FH.R6_C2
import FH.R6_Bal
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open FH.B (gPow)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.B86S
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open Classical in
/-- ordered times in the slab with one of them in I -/
theorem simp_clock (Q : Box) (hl : Q.len < J) (h1 : 1 ≤ Q.len) {I : Set ℝ} (mI : MeasurableSet I) (n : ℕ) :
    ∫⁻ t in {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)}, ∑ i, I.indicator 1 (t i) ≤
      er ((2*Q.len)^n / n.factorial) * volume I := by
  let A : Set ℝ := {t | inT Q J t} ∩ Set.Ioo 0 (J:ℝ)
  have mT : MeasurableSet {t : ℝ | inT Q J t} := inT_meas (J := J) Q
  have mA : MeasurableSet A := mT.inter measurableSet_Ioo
  let a : ℝ → ℝ≥0∞ := {t : ℝ | inT Q J t}.indicator 1
  let χ : ℝ → ℝ≥0∞ := I.indicator 1
  have ma : Measurable a := measurable_one.indicator mT
  have mχ : Measurable χ := measurable_one.indicator mI
  let Ψ : Multiset (ℝ × Unit) → ℝ≥0∞ := fun m => (m.map fun p => a p.1).prod * (m.map fun p => χ p.1).sum
  have e : ∀ (n : ℕ) (ev : Fin n → Unit) (ts : Fin n → ℝ), Ψ (HX.Sh.ms ts ev) = (∏ i, a (ts i)) * ∑ i, χ (ts i) := fun n ev ts => by
    simp only [Ψ, HX.Sh.ms, Multiset.map_map]; rfl
  have hΨ : ∀ (n : ℕ) (ev : Fin n → Unit), Measurable fun ts : Fin n → ℝ => Ψ (HX.Sh.ms ts ev) := fun n ev => by
    simp only [e]
    exact (Finset.measurable_prod _ fun i _ => ma.comp (measurable_pi_apply i)).mul
      (Finset.measurable_sum _ fun i _ => mχ.comp (measurable_pi_apply i))
  have o := HX.Sh.ord Ψ hΨ 0 J n
  rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique] at o
  simp only [e] at o
  have mS : MeasurableSet {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)} := (AR.simp_meas _ _).inter (mall fun i => by
    have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
    exact mi (inT_meas (J := J) Q))
  have mSx : MeasurableSet (HX.Sh.Sx 0 (J:ℝ) n) := HX.Sh.Sx_meas 0 J n
  have s : ∫⁻ t in {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)}, ∑ i, I.indicator 1 (t i) ≤
      ∫⁻ ts in HX.Sh.Sx 0 J n, (∏ i, a (ts i)) * ∑ i, χ (ts i) := by
    rw [← lintegral_indicator mS, ← lintegral_indicator mSx]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ {t : Fin n → ℝ | t ∈ AR.Simp n J ∧ ∀ i, inT Q J (t i)}
    · have h' : t ∈ HX.Sh.Sx 0 (J:ℝ) n := ⟨ht.1.2, ht.1.1⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem h']
      have : ∏ i, a (t i) = 1 := Finset.prod_eq_one fun i _ => Set.indicator_of_mem (show t i ∈ {t : ℝ | inT Q J t} from ht.2 i) _
      rw [this, one_mul]
    · rw [Set.indicator_of_notMem ht]; exact zero_le _
  have mCb : MeasurableSet (HX.Sh.Cb 0 (J:ℝ) (Fin n)) := HX.Sh.Cb_meas 0 J _
  have l : ∫⁻ ts in HX.Sh.Cb 0 J (Fin n), (∏ i, a (ts i)) * ∑ i, χ (ts i) ≤ er ((2*Q.len)^n) * volume I := by
    let B : Fin n → Fin n → Set ℝ := fun i k => if k = i then A ∩ I else A
    have mB : ∀ i, MeasurableSet (Set.univ.pi (B i)) := fun i => MeasurableSet.univ_pi fun k => by
      show MeasurableSet (if k = i then A ∩ I else A); split_ifs <;> [exact mA.inter mI; exact mA]
    have p : ∀ i, volume (Set.univ.pi (B i)) ≤ volume I * er (Q.len) ^ n := fun i => by
      rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine mul_le_mul' ?_ ?_
      · show volume (if i = i then A ∩ I else A) ≤ _
        rw [if_pos rfl]; exact measure_mono Set.inter_subset_right
      · calc _ ≤ ∏ k ∈ Finset.univ.erase i, er Q.len := Finset.prod_le_prod' fun k hk => by
              show volume (if k = i then A ∩ I else A) ≤ _
              rw [if_neg (Finset.ne_of_mem_erase hk)]; exact inT_vol Q hl
          _ = er Q.len ^ (n-1) := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := pow_le_pow_right₀ (by show 1 ≤ ENNReal.ofReal _; rwa [ENNReal.one_le_ofReal]) (Nat.sub_le _ _)
    rw [← lintegral_indicator mCb]
    calc _ ≤ ∫⁻ ts : Fin n → ℝ, ∑ i, (Set.univ.pi (B i)).indicator 1 ts := by
          refine lintegral_mono fun ts => ?_
          by_cases h : ts ∈ HX.Sh.Cb 0 (J:ℝ) (Fin n)
          · rw [Set.indicator_of_mem h, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h2 : ∀ k, inT Q J (ts k)
            · have : ∏ i, a (ts i) = 1 := Finset.prod_eq_one fun i _ => Set.indicator_of_mem (show ts i ∈ {t : ℝ | inT Q J t} from h2 i) _
              rw [this, one_mul]
              by_cases h3 : ts i ∈ I
              · have : ts ∈ Set.univ.pi (B i) := fun k _ => by
                  show ts k ∈ (if k = i then A ∩ I else A)
                  have q : ts k ∈ A := ⟨h2 k, h k⟩
                  split_ifs with hk
                  · subst hk; exact ⟨q,h3⟩
                  · exact q
                rw [Set.indicator_of_mem this]
                exact Set.indicator_le_self' (fun _ _ => zero_le _) _
              · show I.indicator 1 (ts i) ≤ _
                rw [Set.indicator_of_notMem h3]; exact zero_le _
            · push_neg at h2
              obtain ⟨k,hk⟩ := h2
              rw [Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem (show ts k ∉ {t : ℝ | inT Q J t} from hk) _), zero_mul]
              exact zero_le _
          · rw [Set.indicator_of_notMem h]; exact zero_le _
      _ = ∑ i, volume (Set.univ.pi (B i)) := by
          rw [lintegral_finset_sum _ fun i _ => measurable_one.indicator (mB i)]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (mB i)
      _ ≤ ∑ i : Fin n, volume I * er Q.len ^ n := Finset.sum_le_sum fun i _ => p i
      _ = (n : ℝ≥0∞) * (volume I * er Q.len ^ n) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2:ℝ≥0∞)^n * (volume I * er Q.len ^ n) := by
          refine mul_le_mul_right' ?_ _
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      _ = _ := by
          show _ = ENNReal.ofReal _ * _
          rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow]; ring
  refine s.trans ?_
  have f0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  show _ ≤ ENNReal.ofReal _ * _
  rw [ENNReal.ofReal_div_of_pos f0, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.mul_le_iff_le_inv (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)]
  exact o.ge.trans l

open Classical in
/-- number of free interior events with time in I -/
def cnt (Q : Box) (J : ℕ) [NeZero J] (I : Set ℝ) (ω : Hs d) : ℝ≥0∞ :=
  ∑ i, if inA Q J (ω.2 i, ω.1.2.2 i) ∧ (ω.1.2.2 i).isLeft = true ∧ ω.2 i ∈ I then 1 else 0

open Classical in
theorem cnt_glu {Q : Box} {G : Finset (MkB d J)} {e : ExB d J} (hR : Rok Q e) (c : Lin Q J d) (t : Fin c.1.1 → ℝ) (I : Set ℝ) :
    cnt Q J I (glu Q G e c t) ≤ ∑ i, I.indicator 1 (t i) := by
  let f : ℝ × Ac d → ℝ≥0∞ := fun a => if inA Q J a ∧ a.2.isLeft = true ∧ a.1 ∈ I then 1 else 0
  have e0 : cnt Q J I (glu Q G e c t) = ((acs (glu Q G e c t)).map f).sum := by
    unfold cnt acs; rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [e0, ((acs_glu Q G e c t).map f).sum_eq, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have z1 : ((acs e.2.2.1).map f).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact if_neg fun h => hR.out a ha h.1
  have z2 : ((unB G).map f).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    unfold unB at ha
    obtain ⟨z, hz, hza⟩ := List.mem_filterMap.1 ha
    refine if_neg fun h => ?_
    cases z with
    | un x u a₁ a₂ s =>
      simp only [MkB.act, Option.some.injEq] at hza
      rw [← hza] at h; exact absurd h.2.1 (by simp)
    | ps x j => cases hza
    | ed c nm hd => cases hza
  rw [z1, z2, zero_add, add_zero, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun i _ => ?_
  show (if _ then (1:ℝ≥0∞) else 0) ≤ _
  split_ifs with h
  · rw [Set.indicator_of_mem h.2.2]; exact le_rfl
  · exact zero_le _

/-- the constant -/
def cC3 (P : Params) : ℝ := 16641 * (2 + 10560 * P.τ + (2 * (P.τ * |P.μ|) + 1 + |P.ν|))

set_option maxHeartbeats 1000000 in
/-- **the clock of the crude kernel** -/
theorem crude_clock {P : Params} (hτ : 0 ≤ P.τ) (hor : Bool) (Q : CbB d J) {G : Finset (MkB d J)} (bG : BalB G)
    (dG : ∀ z ∈ G, 0 < dep Q.1 z.cell) (e : ExB d J) {I : Set ℝ} (mI : MeasurableSet I) :
    ∫⁻ ω : HB d J, cnt Q.1 J I ω.1 ∂kerC P 0 Q.1 G e ≤ er (Real.exp (cC3 P * Q.1.s ^ 3)) * volume I := by
  classical
  obtain ⟨Q, hcu, s1, hsd, hsJ, hL⟩ := Q
  dsimp only at *
  obtain ⟨-, hLL, hLs, hlen⟩ := hcu
  have hl : Q.len < J := by rw [hlen]; linarith
  have hl1 : 1 ≤ Q.len := by rw [hlen]; linarith
  have h1 : Q.L1 ≤ d := by omega
  have h2 : Q.L2 ≤ d := by omega
  have hd : 2 ≤ d := by
    have : (4:ℝ) ≤ d := by linarith
    have : 4 ≤ d := by exact_mod_cast this
    omega
  by_cases hR : Rok Q e
  swap
  · have : kerC P 0 Q G e = 0 := if_neg hR
    rw [this, lintegral_zero_measure]; exact zero_le _
  set E := Real.exp ((2 * (P.τ * |P.μ|) + 1 + |P.ν|) * ((bs Q d).card * Q.len)) with hE
  let H : Hs d → ℝ≥0∞ := fun ω => cnt Q J I ω
  let β : ℕ → ℝ≥0∞ := fun n => er ((10 * P.τ) ^ n * E)
  have mA : MeasurableSet ({ω : Hs d | Can J ω} ∩ {ω | Kin Q J e.1 e.2.1 ω}) := can_meas.inter (Kin_meas Q _ _)
  have T0 : 0 ≤ 10 * P.τ := by linarith
  have key : ∫⁻ ω : HB d J, H ω.1 ∂kerC P 0 Q G e ≤ ∑' c : Lin Q J d, β c.1.1 * (er ((2*Q.len) ^ c.1.1 / c.1.1.factorial) * volume I) := by
    rw [show kerC P 0 Q G e = _ from if_pos hR, lint_val, restrict_withDensity can_meas]
    refine (lintegral_withDensity_le_lintegral_mul _ (Din_meas P 0 Q) _).trans ?_
    rw [Measure.restrict_restrict can_meas, ← lintegral_indicator mA, lintegral_sum_measure]
    refine ENNReal.tsum_le_tsum fun c => (lintegral_map_le _ _).trans ?_
    have mT : MeasurableSet {t : Fin c.1.1 → ℝ | t ∈ AR.Simp c.1.1 J ∧ ∀ i, inT Q J (t i)} := (AR.simp_meas _ _).inter (mall fun i => by
      have mi : Measurable fun t : Fin c.1.1 → ℝ => t i := measurable_pi_apply i
      exact mi (inT_meas (J := J) Q))
    refine (lintegral_mono_ae (g := fun t => β c.1.1 * ∑ i, I.indicator 1 (t i)) ((ae_restrict_iff' mT).2 (ae_of_all _ fun t ht => ?_))).trans ?_
    · by_cases hω : glu Q G e c t ∈ {ω : Hs d | Can J ω} ∩ {ω | Kin Q J e.1 e.2.1 ω}
      · rw [Set.indicator_of_mem hω]
        have w := wt_le (g := 0) (y := 0) hτ hor le_rfl zero_le_one (by simp) hl h1 h2 hd bG dG hR c ht.2 hω.1 hω.2 _ rfl
        have w1 : Din P 0 Q J (glu Q G e c t) ≤ β c.1.1 := by
          refine le_trans ?_ (w.trans ?_)
          · refine le_mul_of_one_le_right' ?_
            show 1 ≤ ENNReal.ofReal _
            rw [ENNReal.one_le_ofReal]
            have n1 : ‖wiT Q P hor J 0 (glu Q G e c t)‖ = 1 := by
              unfold wiT
              have t1 : ∀ a : Ac d, ta hor (0 : C.Fld) a = 1 := fun a => by cases a <;> simp [ta]
              simp [t1]
            rw [n1, one_mul]; exact Real.one_le_exp (Nat.cast_nonneg _)
          · refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (pow_le_one₀ le_rfl zero_le_one))
        exact mul_le_mul' w1 (cnt_glu hR c t I)
      · rw [Set.indicator_of_notMem hω]; exact zero_le _
    · rw [lintegral_const_mul _ (show Measurable fun t : Fin c.1.1 → ℝ => ∑ i, I.indicator (1 : ℝ → ℝ≥0∞) (t i) from Finset.measurable_sum _ fun i _ => (measurable_one.indicator mI).comp (measurable_pi_apply i))]
      exact mul_le_mul_left' (simp_clock Q hl hl1 mI _) _
  have key2 := key.trans (Lin_sum (d := d) (J := J) Q fun n => β n * (er ((2*Q.len) ^ n / n.factorial) * volume I))
  set S : ℝ := ((bs Q d).card : ℝ) with hS
  have S0 : 0 ≤ S := Nat.cast_nonneg _
  have E0 : 0 < E := Real.exp_pos _
  have l0 := Q.hlen
  have term : ∀ n : ℕ, ((4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) * (β n * (er ((2*Q.len) ^ n / n.factorial) * volume I))) =
      er (4 ^ (bs Q d).card * E) * er ((10560 * P.τ * S * Q.len) ^ n / n.factorial) * volume I := fun n => by
    show _ * (ENNReal.ofReal _ * (ENNReal.ofReal _ * _)) = ENNReal.ofReal _ * ENNReal.ofReal _ * _
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; push_cast; rw [← hS]
    rw [show 10560 * P.τ * S * Q.len = (528 * S) * (10 * P.τ) * (2*Q.len) by ring, mul_pow (528 * S * (10 * P.τ)) (2*Q.len) n, mul_pow (528 * S) (10 * P.τ) n]; ring
  refine key2.trans ?_
  simp only [term]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, exp_sum _ (by positivity)]
  refine mul_le_mul_right' ?_ _
  show ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have L1 : (Q.L1 : ℝ) ≤ 129 * Q.s := by
    have := (abs_le.1 hLs).2; simp only [b₀] at this; norm_num at this; linarith
  have S1 : S ≤ 16641 * Q.s ^ 2 := by
    rw [hS, bs_card Q h1 h2, ← hLL]; push_cast
    have : (0:ℝ) ≤ Q.L1 := Nat.cast_nonneg _
    nlinarith
  have s23 : Q.s ^ 2 ≤ Q.s ^ 3 := pow_le_pow_right₀ s1 (by norm_num)
  have S2 : S ≤ 16641 * Q.s ^ 3 := S1.trans (by linarith)
  have S3 : S * Q.len ≤ 16641 * Q.s ^ 3 := by rw [hlen]; nlinarith
  have f4 : (4:ℝ) ^ (bs Q d).card ≤ Real.exp (2 * S) := by
    have : (4:ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (1:ℝ)
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith
    calc _ ≤ Real.exp 2 ^ (bs Q d).card := pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_nat_mul, hS]; ring_nf
  set B := 2 * (P.τ * |P.μ|) + 1 + |P.ν| with hB
  have B0 : 0 ≤ B := by positivity
  calc _ ≤ Real.exp (2 * S) * E * Real.exp (10560 * P.τ * S * Q.len) := by gcongr
    _ = Real.exp (2 * S + B * (S * Q.len) + 10560 * P.τ * (S * Q.len)) := by rw [hE, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      have a1 := mul_le_mul_of_nonneg_left S3 B0
      have a2 := mul_le_mul_of_nonneg_left S3 (by positivity : 0 ≤ 10560 * P.τ)
      unfold cC3; rw [← hB]; nlinarith
#print axioms simp_clock
#print axioms crude_clock
end FH.B86S
