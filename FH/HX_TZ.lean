/-
FH.HX_TZ: grid sums over dyadic shells: `dyad`, `sum_k1`, `sum_k2`, `sum_k3`, bounds for `κ`.
-/
import FH.HX_TY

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
lemma kap2_dq (q : HI.Site L) : kap2 q = dq q := by
  rw [dq_eq]; unfold kap2; rw [Fintype.sum_bool]
  have : ∀ θ : ℝ, ‖1 - Complex.exp (Complex.I * (θ:ℂ))‖^2 = 2 * (1 - Real.cos θ) := fun θ => by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im]
    have b := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [this, this]; ring
lemma kap2_lb (q : HI.Site L) : pinf q ^ 2 / 4 ≤ kap2 q := by
  rw [kap2_dq]; refine le_trans ?_ (dq_quarter q)
  unfold pinf; rcases max_cases |pj q false| |pj q true| with h | h <;> rw [h.1, sq_abs]
  · have := sq_nonneg (pj q true); linarith
  · have := sq_nonneg (pj q false); linarith
lemma kap2_ub (q : HI.Site L) : kap2 q ≤ 2 * pinf q ^ 2 := by
  unfold kap2; rw [Fintype.sum_bool]
  have : ∀ j, ‖1 - Complex.exp (Complex.I * (pj q j : ℂ))‖^2 ≤ pinf q ^ 2 := fun j => pow_le_pow_left₀ (norm_nonneg _) ((exp1 _).trans (pj_le q j)) 2
  linarith [this true, this false]
lemma pinf_p {q : HI.Site L} (h : q ≠ 0) : 0 < pinf q := lt_of_le_of_ne (pinf0 q) fun e => h ((pinf_eq_zero q).mp e.symm)
lemma kap2_p {q : HI.Site L} (h : q ≠ 0) : 0 < kap2 q := lt_of_lt_of_le (by have := pinf_p h; positivity) (kap2_lb q)
/-- grid scale -/
lemma pinf_g {q : HI.Site L} (h : 0 < pinf q) : 1 / Nn L ≤ pinf q ^ 2 := by
  have a := pinf_grid h
  have L0 : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have b : 1 / (L:ℝ) ≤ pinf q := le_trans (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) L0.le) a
  have := pow_le_pow_left₀ (by positivity) b 2; unfold Nn; rwa [div_pow, one_pow] at this
lemma pinf_4 (q : HI.Site L) : pinf q ≤ 4 := by
  have h : ∀ j, |pj q j| ≤ 4 := fun j => (pj_bd q j).trans Real.pi_le_four
  exact max_le (h false) (h true)
/-- the shells -/
def Sh (L : ℕ) [NeZero L] (v : ℝ) : Finset (HI.Site L) := Finset.univ.filter fun q => v/2 < pinf q ∧ pinf q ≤ v
def Dk (L : ℕ) [NeZero L] (v : ℝ) : Finset (HI.Site L) := Finset.univ.filter fun q => 0 < pinf q ∧ pinf q ≤ v
/-- **dyadic summation** -/
theorem dyad {f : HI.Site L → ℝ} (f0 : ∀ q, 0 ≤ f q) {γ C v0 : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (h : ∀ v, 0 < v → v ≤ v0 → ∑ q ∈ Sh L v, f q ≤ C * v^γ) {v : ℝ} (hv : 0 < v) (hv0 : v ≤ v0) :
    ∑ q ∈ Dk L v, f q ≤ C / (1 - (1/2)^γ) * v^γ := by
  classical
  have c1 : (1/2:ℝ)^γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  set K := C / (1 - (1/2)^γ) with hK
  have K0 : 0 ≤ K := div_nonneg hC (by linarith)
  have KC : C + K * (1/2)^γ = K := by rw [hK]; have : 1 - (1/2:ℝ)^γ ≠ 0 := by linarith
                                      field_simp; ring
  have key : ∀ n : ℕ, ∀ v : ℝ, 0 < v → v ≤ v0 → ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => v / 2^n < pinf q ∧ pinf q ≤ v), f q ≤ K * v^γ := fun n => by
    induction n with
    | zero => intro v hv _; rw [Finset.filter_false_of_mem (fun q _ => by rw [pow_zero, div_one]; intro h; linarith [h.1, h.2])]; rw [Finset.sum_empty]; positivity
    | succ n ih =>
      intro v hv hv0
      have b := ih (v/2) (by positivity) (by linarith)
      have c : (Finset.univ.filter fun q : HI.Site L => v / 2^(n+1) < pinf q ∧ pinf q ≤ v) ⊆ Sh L v ∪ (Finset.univ.filter fun q : HI.Site L => v/2/2^n < pinf q ∧ pinf q ≤ v/2) := fun q hq => by
        simp only [Sh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        by_cases h : v/2 < pinf q
        · exact Or.inl ⟨h, hq.2⟩
        · exact Or.inr ⟨by rw [div_div, ← pow_succ']; exact hq.1, not_lt.mp h⟩
      have d := Finset.sum_le_sum_of_subset_of_nonneg (f := f) c fun q _ _ => f0 q
      have e := Finset.sum_union_inter (s₁ := Sh L v) (s₂ := Finset.univ.filter fun q : HI.Site L => v/2/2^n < pinf q ∧ pinf q ≤ v/2) (f := f)
      have g : 0 ≤ ∑ q ∈ Sh L v ∩ (Finset.univ.filter fun q : HI.Site L => v/2/2^n < pinf q ∧ pinf q ≤ v/2), f q := Finset.sum_nonneg fun q _ => f0 q
      have k : (v/2)^γ = (1/2)^γ * v^γ := by rw [← Real.mul_rpow (by norm_num) hv.le]; congr 1; ring
      rw [k] at b
      have := h v hv hv0
      calc _ ≤ C * v^γ + K * ((1/2)^γ * v^γ) := by linarith
        _ = (C + K * (1/2)^γ) * v^γ := by ring
        _ = _ := by rw [KC]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ q : HI.Site L, 0 < pinf q → v / 2^n < pinf q := by
    have : ∀ q : HI.Site L, ∃ n : ℕ, 0 < pinf q → ∀ m ≥ n, v / 2^m < pinf q := fun q => by
      by_cases h : 0 < pinf q
      · have t : Tendsto (fun n : ℕ => v / 2^n) atTop (𝓝 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul v
          rw [mul_zero] at this; refine this.congr fun n => ?_; rw [one_div, inv_pow]; rfl
        obtain ⟨n, hn⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds h)); exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose g hg using this
    exact ⟨Finset.univ.sup g, fun q hq => hg q hq _ (Finset.le_sup (Finset.mem_univ q))⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => f0 q) (key n v hv hv0)
  simp only [Dk, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact ⟨hn q hq.1, hq.2⟩
lemma Sh_card {v : ℝ} (hv : 0 < v) : ((Sh L v).card : ℝ) ≤ v^2 * Nn L := shell_card hv _ fun p hp => (Finset.mem_filter.mp hp).2
lemma Dk_all : Dk L 4 = Finset.univ.erase 0 := by
  ext q; simp only [Dk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h.1, fun h => ⟨pinf_p h, pinf_4 q⟩⟩
/-- a power sum -/
lemma pow_sum {γ : ℝ} (hγ : 0 < γ) (h2 : γ ≤ 2) : ∑ q ∈ Finset.univ.erase (0 : HI.Site L), pinf q ^ (γ - 2) ≤ 4 / (1 - (1/2)^γ) * 4^γ * Nn L := by
  have N0 := Nn_pos (L := L)
  have := dyad (L := L) (f := fun q => pinf q ^ (γ - 2)) (fun q => Real.rpow_nonneg (pinf0 q) _) (C := 4 * Nn L) (v0 := 4) hγ (by positivity) (fun v hv _ => ?_) (v := 4) (by norm_num) le_rfl
  · rw [Dk_all] at this; refine this.trans (le_of_eq (by ring))
  · refine (Finset.sum_le_sum (g := fun _ => (v/2)^(γ - 2)) fun q hq => ?_).trans ?_
    · have := (Finset.mem_filter.mp hq).2; exact Real.rpow_le_rpow_of_nonpos (by positivity) this.1.le (by linarith)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have e : (v/2)^(γ - 2) = v^(γ-2) * (1/2)^(γ-2) := by rw [← Real.mul_rpow hv.le (by norm_num)]; congr 1; ring
      have e2 : v^(γ - 2) * v^2 = v^γ := by rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv]; congr 1; push_cast; ring
      have e3 : (1/2:ℝ)^(γ - 2) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith : (-2:ℝ) ≤ γ - 2)).trans (le_of_eq ?_)
        rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]; norm_num
      have p0 := Real.rpow_nonneg hv.le (γ - 2)
      calc _ ≤ v^2 * Nn L * (v/2)^(γ - 2) := mul_le_mul_of_nonneg_right (Sh_card hv) (Real.rpow_nonneg (by positivity) _)
        _ = (v^(γ - 2) * v^2) * Nn L * (1/2)^(γ-2) := by rw [e]; ring
        _ ≤ (v^(γ - 2) * v^2) * Nn L * 4 := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by rw [e2]; ring
/-- `N⁻¹∑ |q|⁻¹ ≤ C` -/
lemma sum_k1 : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∑ q ∈ Finset.univ.erase (0 : HI.Site L), (pinf q)⁻¹ ≤ C * Nn L := by
  refine ⟨32, by norm_num, fun L _ => ?_⟩
  have := pow_sum (L := L) (γ := 1) one_pos (by norm_num)
  rw [Real.rpow_one, Real.rpow_one, show (4 / (1 - 1/2) * 4 : ℝ) = 32 by norm_num, show (1:ℝ) - 2 = -1 by norm_num] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) this
  rw [Real.rpow_neg_one]
/-- `N⁻¹∑_{|q| > s³²} |q|⁻² ≤ C s⁻²` -/
lemma sum_k2 : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∀ s : ℝ, 0 < s → ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32 < pinf q), (pinf q ^ 2)⁻¹ ≤ C * (s^2)⁻¹ * Nn L := by
  have c1 : (1/2:ℝ)^(1/16:ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 1 (4 / (1 - (1/2)^(1/16:ℝ)) * 4^(1/16:ℝ)), le_max_left _ _, fun L _ s hs => ?_⟩
  have N0 := Nn_pos (L := L)
  have h := pow_sum (L := L) (γ := 1/16) (by norm_num) (by norm_num)
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) N0.le)
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32 < pinf q), (pinf q ^ 2)⁻¹ ≤ (s^2)⁻¹ * ∑ q ∈ Finset.univ.erase (0 : HI.Site L), pinf q ^ ((1/16:ℝ) - 2) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun q => (s^2)⁻¹ * pinf q ^ ((1/16:ℝ) - 2)) fun q hq => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => mul_nonneg (by positivity) (Real.rpow_nonneg (pinf0 q) _))
    · have hq := (Finset.mem_filter.mp hq).2
      have p0 : 0 < pinf q := lt_trans (by positivity) hq
      have e : (pinf q ^ 2)⁻¹ = pinf q ^ (-(1/16:ℝ)) * pinf q ^ ((1/16:ℝ) - 2) := by
        rw [← Real.rpow_add p0, show -(1/16:ℝ) + (1/16 - 2) = -((2:ℕ):ℝ) by push_cast; ring, Real.rpow_neg p0.le, Real.rpow_natCast]
      have e2 : (s^2)⁻¹ = (s^32) ^ (-(1/16:ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast s 32, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 2]; norm_num
      rw [e, e2]; exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hq.le (by norm_num)) (Real.rpow_nonneg p0.le _)
    · have hq := (Finset.mem_filter.mp hq).2
      refine Finset.mem_erase.mpr ⟨fun e => ?_, Finset.mem_univ _⟩
      rw [e, (pinf_eq_zero _).mpr rfl] at hq; have := pow_pos hs 32; linarith
  refine h2.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans (le_of_eq (by ring)))
/-- `N⁻²∑ |q|⁻² ≤ C` -/
lemma sum_k3 : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∑ q ∈ Finset.univ.erase (0 : HI.Site L), (pinf q ^ 2)⁻¹ ≤ C * (Nn L)^2 := by
  obtain ⟨C, hC, h⟩ := sum_k1
  refine ⟨C, hC, fun L _ => ?_⟩
  have N0 := Nn_pos (L := L)
  have k : ∀ q ∈ Finset.univ.erase (0 : HI.Site L), (pinf q ^ 2)⁻¹ ≤ Nn L * (pinf q)⁻¹ := fun q hq => by
    have p0 := pinf_p (Finset.ne_of_mem_erase hq)
    have g := pinf_g p0
    have L0 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have a : 1 / Nn L ≤ pinf q := by
      have : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0, one_mul]; exact N1
      by_contra hc; push_neg at hc
      have : pinf q ^ 2 < 1 / Nn L := by nlinarith [show 0 < 1 / Nn L by positivity]
      linarith
    rw [pow_two, mul_inv]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_le_comm₀ p0 N0, ← one_div]; exact a
  refine (Finset.sum_le_sum k).trans ?_
  rw [← Finset.mul_sum]; have := mul_le_mul_of_nonneg_left (h L inferInstance) N0.le; linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.sum_k1
#print axioms FH.HX.Pm.sum_k2
#print axioms FH.HX.Pm.sum_k3
