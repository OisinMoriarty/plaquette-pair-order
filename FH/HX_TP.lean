/-
FH.HX_TP: the seed in a filtered Gibbs state: `seed_zero`.  A normalised `g ρ g` with `Wd` has zero-mode mass at least 0.0301.
-/
import FH.HX_TO
import FH.I_Seed
import FH.HX_I7
import FH.HX_I8
import FH.HX_I9
import FH.HX_H3

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L]
/-- sharp form of `mass_avg` -/
lemma mass_avg' {ρ σ : SOp L} {c : HI.Site L → ℂ} (h : ∀ x y, T2 ρ x y = c (y - x))
    (h' : ∀ x y, T2 σ x y = if y - x = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i (y - x))).re : ℝ) : ℂ))
    (S : HI.Site L → Prop) [DecidablePred S] (hS : ∀ i p, S (sqi L i p) ↔ S p) : massD (bS L) σ S - massD (bS L) ρ S = (wS S 0).re * (1/2 - (c 0).re) := by
  rw [massD_c (c := fun d => if d = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i d)).re : ℝ) : ℂ)) h' S, massD_c h S]
  let f : HI.Site L → ℝ := fun d => if d = 0 then 0 else (wS S d).re * (c d).re
  have f1 : (∑ d, wS S d * c d).re = (wS S 0).re * (c 0).re + ∑ d, f d := by
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ← Finset.add_sum_erase _ f (Finset.mem_univ (0 : HI.Site L))]
    simp only [f, if_true, zero_add]; rw [Complex.mul_re, wS_im S hS, zero_mul, sub_zero]; congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_neg (Finset.ne_of_mem_erase hd), Complex.mul_re, wS_im S hS, zero_mul, sub_zero]
  have f2 : (∑ d, wS S d * (if d = 0 then 1/2 else (((1/8) * ∑ i, (c (sqi L i d)).re : ℝ) : ℂ))).re = (wS S 0).re * (1/2) + ∑ d, (1/8) * ∑ i, f (sqi L i d) := by
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ← Finset.add_sum_erase _ (fun d => (1/8) * ∑ i, f (sqi L i d)) (Finset.mem_univ (0 : HI.Site L))]
    simp only [f, if_true, sqi_zero, Finset.sum_const_zero, mul_zero, zero_add]; congr 1
    · rw [Complex.mul_re, wS_im S hS, zero_mul, sub_zero]; norm_num
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd := Finset.ne_of_mem_erase hd
    rw [if_neg hd, Complex.re_mul_ofReal]
    simp only [if_neg (sqi_ne _ hd), wS_sq S hS]; rw [← Finset.mul_sum]; ring
  have f3 : ∑ d, (1/8) * ∑ i, f (sqi L i d) = ∑ d, f d := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ i, ∑ d, f (sqi L i d) = ∑ d, f d := fun i => Equiv.sum_comp (sqe L i) f
    simp only [this]; rw [Finset.sum_const]; simp [Fintype.card_prod]
  rw [f1, f2, f3]; ring
lemma wS_c (S : HI.Site L → Prop) [DecidablePred S] : (wS S 0).re = (Nn L)⁻¹ * ((Finset.univ.filter S).card : ℝ) := by
  unfold wS; simp only [chi_zero, map_one]; rw [Finset.sum_boole, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.natCast_re]
lemma pinf0 (q : HI.Site L) : 0 ≤ pinf q := (abs_nonneg _).trans (le_max_left _ _)
/-- number of momenta in a punctured disk -/
lemma card_disk {u : ℝ} (hu : 0 < u) : ((Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u).card : ℝ) ≤ 2 * u^2 * Nn L := by
  classical
  have N0 := Nn_pos (L := L)
  have key : ∀ n : ℕ, ∀ v : ℝ, 0 < v → ((Finset.univ.filter fun q : HI.Site L => v / 2^n < pinf q ∧ pinf q ≤ v).card : ℝ) ≤ 2 * v^2 * Nn L := fun n => by
    induction n with
    | zero => intro v hv; rw [Finset.filter_false_of_mem (fun q _ => by rw [pow_zero, div_one]; intro h; linarith [h.1, h.2])]; rw [Finset.card_empty, Nat.cast_zero]; positivity
    | succ n ih =>
      intro v hv
      have a := shell_card hv (Finset.univ.filter fun q : HI.Site L => v/2 < pinf q ∧ pinf q ≤ v) (fun p hp => (Finset.mem_filter.mp hp).2)
      have b := ih (v/2) (by positivity)
      have c : (Finset.univ.filter fun q : HI.Site L => v / 2^(n+1) < pinf q ∧ pinf q ≤ v) ⊆ (Finset.univ.filter fun q : HI.Site L => v/2 < pinf q ∧ pinf q ≤ v) ∪ (Finset.univ.filter fun q : HI.Site L => v/2/2^n < pinf q ∧ pinf q ≤ v/2) := fun q hq => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        by_cases h : v/2 < pinf q
        · exact Or.inl ⟨h, hq.2⟩
        · exact Or.inr ⟨by rw [div_div, ← pow_succ']; exact hq.1, not_lt.mp h⟩
      have d : ((Finset.univ.filter fun q : HI.Site L => v / 2^(n+1) < pinf q ∧ pinf q ≤ v).card : ℝ) ≤ ((Finset.univ.filter fun q : HI.Site L => v/2 < pinf q ∧ pinf q ≤ v).card : ℝ) + ((Finset.univ.filter fun q : HI.Site L => v/2/2^n < pinf q ∧ pinf q ≤ v/2).card : ℝ) := by exact_mod_cast (Finset.card_le_card c).trans (Finset.card_union_le _ _)
      have : 0 ≤ v^2 * Nn L := by positivity
      linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ q : HI.Site L, 0 < pinf q → u / 2^n < pinf q := by
    have : ∀ q : HI.Site L, ∃ n : ℕ, 0 < pinf q → ∀ m ≥ n, u / 2^m < pinf q := fun q => by
      by_cases h : 0 < pinf q
      · have t : Tendsto (fun n : ℕ => u / 2^n) atTop (𝓝 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul u
          rw [mul_zero] at this; refine this.congr fun n => ?_; rw [one_div, inv_pow]; rfl
        obtain ⟨n, hn⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds h)); exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using this
    exact ⟨Finset.univ.sup f, fun q hq => hf q hq _ (Finset.le_sup (Finset.mem_univ q))⟩
  refine le_trans ?_ (key n u hu); rw [Nat.cast_le]; refine Finset.card_le_card fun q hq => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact ⟨hn q hq.1, hq.2⟩

lemma ti_mom {ρ : SOp L} (h : Mom 0 ρ) : TransInv ρ := fun a => by
  have := mom0_iff.mp h (-a)
  have e : (eT (-a) : Spin L ≃ Spin L) = pE (Equiv.addRight a) := by
    unfold eT; ext s x; show s ((Equiv.addRight (-a)).symm x) = s (Equiv.addRight a x); simp
  rw [e] at this; exact this
lemma opN_nS : opN (nS L) ≤ Nn L := by
  rw [nS_nx]; refine (opN_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans ?_)
  · unfold nx; exact (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bS_le x)) (opN_nonneg _) (bS_le x))
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact le_of_eq (by exact_mod_cast card_site (L := L))
lemma norm_ev_le' (v : Vec (Spin L)) (A : SOp L) (h : ‖v‖ = 1) : ‖ev v A‖ ≤ opN A := by
  have := norm_inner_le_norm (𝕜 := ℂ) v (act A v); have b := act_le A v; rw [h] at this b; unfold ev; linarith
/-- entropy bound -/
lemma ent_ge {σ : SOp L} (h : IsState σ) : -(Nn L * Real.log 2) ≤ (HI.fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re := by
  have h0 : Herm (0 : SOp L) := by unfold Herm; exact conjTranspose_zero
  have a := gib_var h0 h one_pos
  have p : pf 1 (0 : SOp L) = Fintype.card (Spin L) := by
    have b := pf_sh (H := (0 : SOp L)) h0 1 0
    unfold pf gexp; rw [show HI.fcal (0 : SOp L) (fun x => ((Real.exp (-1 * x) : ℝ):ℂ)) = 1 from ?_]
    · rw [trace_one]; exact Complex.natCast_re _
    · have : ∀ i, eE (0 : SOp L) h0 i = 0 := fun i => by
        rw [← eE_form h0 i]; unfold ev act; simp
      rw [← fcal_one h0]; exact fcal_ext h0 fun i => by rw [this]; simp
  rw [p] at a; unfold freeE at a
  have c : Real.log (Fintype.card (Spin L)) = Nn L * Real.log 2 := by
    have e : Fintype.card (Spin L) = 2 ^ (Fintype.card (HI.Site L)) := by rw [Fintype.card_fun, Fintype.card_bool]
    have e' : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
    rw [e]; push_cast; rw [Real.log_pow, e']
  rw [c] at a; unfold ex at a; rw [mul_zero, trace_zero, Complex.zero_re, zero_add, inv_one, one_mul, one_mul] at a; exact a
set_option maxHeartbeats 1600000 in
/-- **the seed in a filtered Gibbs state** -/
theorem seed_zero {C0 : ℝ} (hC : 1 ≤ C0) : ∃ μ1 : ℝ, 0 < μ1 ∧ ∃ L1 : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ (β μ M : ℝ) (g : SOp L) (J : HI.Site L → ℝ),
    |μ| ≤ μ1 → Wd C0 β μ M g J → 0.0301 * dG β (Hm L μ) g ≤ dG β (Hm L μ) (bp (bS L) 0 * g) := by
  have K4 := KW_nn C0
  obtain ⟨u, hu, hu13, huK⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1e-13 ∧ 4 * KW C0 * Real.sqrt u ≤ 0.0003 := by
    have K0 : 0 < KW C0 := by linarith
    refine ⟨(1e-7 / KW C0)^2, by positivity, ?_, ?_⟩
    · rw [div_pow]; have : 1 ≤ KW C0 ^2 := by nlinarith
      exact (div_le_self (by norm_num) this).trans (by norm_num)
    · rw [Real.sqrt_sq (by positivity)]; field_simp; norm_num
  obtain ⟨n1, hn1⟩ := exists_nat_ge ((C0 + 5) * 2 / u^3)
  refine ⟨u^3/4, by positivity, 10^11 + n1, fun L nz hev hL β μ M g J hμ w => ?_⟩
  have L11 : 10^11 ≤ L := by omega
  have LR : (10:ℝ)^11 ≤ L := by exact_mod_cast L11
  have Ln : (n1:ℝ) ≤ L := by exact_mod_cast (by omega : n1 ≤ L)
  have LN : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have N0 := Nn_pos (L := L)
  have hH : Herm (Hm L μ) := Hm_h μ
  have β0 : 0 < β := N0.trans_le w.bN
  set ρ := rG β (Hm L μ) with hρ
  have st : IsState ρ := rG_state hH β
  set p := dG β (Hm L μ) g with hp
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) w.hp
  have pe : ∀ X : SOp L, dG β (Hm L μ) X = (ex ρ (Xᴴ * X)).re := fun X => by unfold dG; rw [gib_rG]
  have p0' : 0 < (ex ρ (gᴴ * g)).re := by rw [← pe]; exact p0
  set σ : SOp L := (((ex ρ (gᴴ * g)).re)⁻¹ : ℂ) • (g * ρ * gᴴ) with hσ
  have sσ : IsState σ := st_conj st g p0'
  have eσ : ∀ X : SOp L, (ex σ (Xᴴ * X)).re = p⁻¹ * dG β (Hm L μ) (X * g) := fun X => by
    rw [hσ, ex_smull, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← pe, pe (X * g)]; congr 2
    unfold ex; rw [conjTranspose_mul, show g * ρ * gᴴ * (Xᴴ * X) = g * (ρ * (gᴴ * (Xᴴ * X))) by simp only [mul_assoc], trace_mul_comm]; congr 1; simp only [mul_assoc]
  have mσ : Mom 0 σ := by
    have := ((w.gm.mul (rG_mom β μ)).mul w.gm.star).smul (((ex ρ (gᴴ * g)).re)⁻¹ : ℂ)
    simpa using this
  have tσ := ti_mom mσ
  -- energy
  have fr := trial0 (G := g) hH β0 p0
  rw [← hρ, ← hσ] at fr
  have g2 : (opN g)^2 ≤ 1 := pow_le_one₀ (opN_nonneg _) w.g1
  have lg : Real.log ((opN g)^2 / p) ≤ 4 * Nn L := by
    have gp : 0 < opN g := by
      refine lt_of_le_of_ne (opN_nonneg _) fun h => ?_
      have := (Complex.re_le_norm _).trans ((ex_le st (gᴴ * g)).trans (opN_mul _ _)); rw [← h, mul_zero] at this; linarith
    have a : (opN g)^2 / p ≤ (Nn L)^4 := by
      rw [div_le_iff₀ p0]; have := mul_le_mul_of_nonneg_left w.hp (show 0 ≤ (Nn L)^4 by positivity)
      rw [← mul_pow, mul_inv_cancel₀ N0.ne', one_pow] at this; linarith
    refine (Real.log_le_log (by positivity) a).trans ?_
    rw [Real.log_pow]; have := Real.log_le_sub_one_of_pos N0; push_cast; linarith
  have bi : β⁻¹ * Nn L ≤ 1 := by rw [inv_mul_le_iff₀ β0]; linarith [w.bN]
  have t3 : β⁻¹ * Real.log ((opN g)^2 / p) ≤ 4 := by
    have := mul_le_mul_of_nonneg_left lg (inv_pos.mpr β0).le; linarith
  have t2 : EG β (Hm L μ) g / p ≤ C0 := by
    rw [div_le_iff₀ p0]
    have M1 : 1 ≤ M := by
      by_contra h; push_neg at h
      have := pow_lt_one₀ w.M0.le h (show 4 ≠ 0 by norm_num); rw [w.ML] at this; linarith
    have : (M⁻¹)^7 ≤ 1 := pow_le_one₀ (inv_pos.mpr w.M0).le (inv_le_one_of_one_le₀ M1)
    have a := w.hE; have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (show 0 ≤ C0 by linarith)) p0.le; linarith
  have t4 : -1 ≤ β⁻¹ * (HI.fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re := by
    have a := mul_le_mul_of_nonneg_left (ent_ge sσ) (inv_pos.mpr β0).le
    have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have l0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : β⁻¹ * Nn L * Real.log 2 ≤ 1 := mul_le_one₀ bi l0 l2
    linarith
  have t1 : -(β⁻¹ * Real.log (pf β (Hm L μ))) ≤ gs (Hm L μ) := by
    have a := mul_le_mul_of_nonneg_left (pf_bd hH β0).1 (inv_pos.mpr β0).le
    rw [mul_neg, inv_mul_cancel_left₀ β0.ne'] at a; linarith
  have t0 : gs (Hm L μ) ≤ EX L + |μ| * Nn L := by
    obtain ⟨v, v1, ve⟩ := gs_att (H := HX L) HX_h
    refine (gs_le (Hm L μ) v v1).trans ?_
    have a : ev v (Hm L μ) = ev v (HX L) - (μ:ℂ) * ev v (nS L) := by
      unfold Hm; rw [sub_eq_add_neg, ← neg_smul, ev_add, ev_smul]; ring
    rw [a, Complex.sub_re, Complex.re_ofReal_mul, ve]
    have b : |(ev v (nS L)).re| ≤ Nn L := (Complex.abs_re_le_norm _).trans (((norm_ev_le' _ _ v1)).trans opN_nS)
    have c := neg_abs_le (μ * (ev v (nS L)).re); rw [abs_mul] at c
    have d := mul_le_mul_of_nonneg_left b (abs_nonneg μ); unfold EX; linarith
  have t5 : (ex σ (HX L)).re ≤ (ex σ (Hm L μ)).re + |μ| * Nn L := by
    have a : ex σ (Hm L μ) = ex σ (HX L) - (μ:ℂ) * ex σ (nS L) := by unfold Hm; rw [ex_sub', ex_smul']
    rw [a, Complex.sub_re, Complex.re_ofReal_mul]
    have b := nS_bd sσ
    have c := le_abs_self (μ * (ex σ (nS L)).re); rw [abs_mul] at c
    have d := mul_le_mul_of_nonneg_left b (abs_nonneg μ); linarith
  have hx : exc σ ≤ u^3 := by
    unfold exc; rw [div_le_iff₀ N0]; unfold freeE at fr
    have a : (C0 + 5) * 2 ≤ u^3 * Nn L := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < u^3)).mp (hn1.trans (Ln.trans LN)); linarith
    have b := mul_le_mul_of_nonneg_right hμ N0.le
    linarith
  -- symmetrisation
  have hc : ∀ x y, T2 σ x y = T2 σ 0 (y - x) := fun x y => by
    have := T2_perm (Equiv.addRight x) σ x y; rw [show permS (Equiv.addRight x) σ = σ from tσ x] at this
    rw [this]; congr 1 <;> simp [sub_eq_add_neg]
  have h3 := r3_T sσ tσ
  have xr : exc (r3 σ) = exc σ := by unfold exc; rw [en_avg (by omega) (c := T2 σ 0) hc h3]
  have se := I_11_of I_7_proof I_8_proof I_9_proof L nz hev L11 u hu hu13 (r3 σ) (r3_symm sσ) (xr ▸ hx)
  have df := mass_avg' (c := T2 σ 0) hc h3 (fun q => pinf q ≤ u) (fun i q => by show pinf _ ≤ u ↔ _; rw [pinf_sqi])
  have c0 : |1/2 - (T2 σ 0 0).re| ≤ 1/2 := by
    have a : 0 ≤ (T2 σ 0 0).re := ex_sq_nn sσ (bS L 0)
    have b : (T2 σ 0 0).re ≤ 1 := (Complex.re_le_norm _).trans ((ex_le sσ _).trans ((opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bS_le 0)) (opN_nonneg _) (bS_le 0))))
    rw [abs_le]; constructor <;> linarith
  have cd : (wS (fun q : HI.Site L => pinf q ≤ u) 0).re ≤ 1/10^11 + 2 * u^2 := by
    rw [wS_c, inv_mul_le_iff₀ N0]
    have a := card_disk (L := L) hu
    have b : (Finset.univ.filter fun q : HI.Site L => pinf q ≤ u) ⊆ {0} ∪ (Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u) := fun q hq => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hq ⊢
      rcases (pinf0 q).eq_or_lt with h | h
      · exact Or.inl ((pinf_eq_zero q).mp h.symm)
      · exact Or.inr ⟨h, hq⟩
    have c : ((Finset.univ.filter fun q : HI.Site L => pinf q ≤ u).card : ℝ) ≤ 1 + ((Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u).card : ℝ) := by
      have := (Finset.card_le_card b).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at this; exact_mod_cast this
    have d : 1 ≤ Nn L * (1/10^11) := by
      rw [mul_one_div, le_div_iff₀ (by norm_num)]; linarith
    linarith
  have w0 : 0 ≤ (wS (fun q : HI.Site L => pinf q ≤ u) 0).re := by rw [wS_c]; positivity
  have ms := mode_sum w hu (hu13.trans (by norm_num))
  have split : mDisk (bS L) σ u = p⁻¹ * dG β (Hm L μ) (bp (bS L) 0 * g) + p⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hm L μ) (bp (bS L) q * g) := by
    unfold mDisk massD; simp only [eσ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), if_pos (by rw [(pinf_eq_zero (0 : HI.Site L)).mpr rfl]; exact hu.le), ← Finset.sum_filter, Finset.mul_sum]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    rw [and_congr_left_iff]; intro _; rw [(pinf0 q).lt_iff_ne, ne_eq, ne_eq, not_iff_not, eq_comm (a := (0:ℝ)), pinf_eq_zero]
  have ms' : p⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hm L μ) (bp (bS L) q * g) ≤ 0.0003 := by
    rw [inv_mul_le_iff₀ p0]; have := mul_le_mul_of_nonneg_right huK p0.le; linarith
  have fin : mDisk (bS L) (r3 σ) u - mDisk (bS L) σ u ≤ (1/10^11 + 2 * u^2) * (1/2) := by
    unfold mDisk; rw [df]; exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c0) w0).trans (mul_le_mul_of_nonneg_right cd (by norm_num))
  have u2 : u^2 ≤ 1e-13 := by nlinarith
  have : 0.0301 ≤ p⁻¹ * dG β (Hm L μ) (bp (bS L) 0 * g) := by rw [split] at fin; norm_num at fin se ⊢; norm_num at u2; linarith
  rw [le_inv_mul_iff₀ p0] at this; linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.seed_zero
#print axioms FH.HX.Pm.ent_ge
#print axioms FH.HX.Pm.card_disk
#print axioms FH.HX.Pm.mass_avg'
