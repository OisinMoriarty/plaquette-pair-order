/-
FH.W15_Zex. (A1) **`Tj x 1 (psi Z x) (zex Z)`** for every source with `Z.Ok`: the exact jet `V84Z.zex` consists of the mixed Taylor
coefficients at 0 of the time-ordered trace with probe strengths. No commutation of the density operators is used. No axioms, no `sorry`.
-/
import FH.W15_Jet
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E]
variable {Z : Src n T X E} {x : Fin 4 → Coord T X E}

/-! ## the event variables among the four slot variables -/
theorem nu_rect (μ : Fin 4 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (S : Fin 4 → Set ℝ) :
    nu μ {r | ∀ i, V84Z.quad ℝ r i ∈ S i} = ∏ i, μ i (S i) := by
  have e : {r : R4 | ∀ i, V84Z.quad ℝ r i ∈ S i} = S 0 ×ˢ (S 1 ×ˢ (S 2 ×ˢ S 3)) := by
    ext r
    simp only [Set.mem_setOf_eq, Fin.forall_fin_succ, Set.mem_prod]
    simp [V84Z.quad]
  rw [e, nu, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
  ring

def pick (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) (r : R4) : Fin N → ℝ := fun j => V84Z.quad ℝ r (e j : Fin 4)
theorem pick_meas (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) : Measurable (pick s e) :=
  measurable_pi_lambda _ fun j => quad_meas _

theorem ms_ev {s : Finset (Fin 4)} {k : Fin 4} (h : k ∈ Ev x s) : Z.ms (mask x s k) = volume.restrict (Set.Ioc 0 Z.β) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  rw [mask, if_pos h1]
  cases hx : x k with
  | inl a => rw [hx] at h2; exact h2.elim
  | inr e => rfl
theorem ms_no {s : Finset (Fin 4)} {k : Fin 4} (h : k ∉ Ev x s) : Z.ms (mask x s k) = Measure.dirac 0 := by
  unfold mask
  split_ifs with h1
  · cases hx : x k with
    | inl a => rfl
    | inr e => exact absurd (Finset.mem_filter.2 ⟨h1, by rw [hx]; trivial⟩) h
  · rfl

theorem pick_map (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) :
    Measure.map (pick s e) (nu fun i => Z.ms (mask x s i)) = cube Z N := by
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply (pick_meas s e) (MeasurableSet.univ_pi hS)]
  let U : Fin 4 → Set ℝ := fun i => if h : i ∈ Ev x s then S (e.symm ⟨i,h⟩) else Set.univ
  have e1 : pick s e ⁻¹' Set.univ.pi S = {r | ∀ i, V84Z.quad ℝ r i ∈ U i} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq, pick]
    constructor
    · intro h i
      by_cases hi : i ∈ Ev x s
      · simp only [U, dif_pos hi]
        have := h (e.symm ⟨i,hi⟩)
        rwa [Equiv.apply_symm_apply] at this
      · simp only [U, dif_neg hi, Set.mem_univ]
    · intro h j
      have := h (e j)
      simp only [U, dif_pos (e j).2, Subtype.coe_eta, Equiv.symm_apply_apply] at this
      exact this
  rw [e1, nu_rect, ← Finset.prod_subset (Finset.subset_univ (Ev x s)) fun i _ hi => by
      simp only [U, dif_neg hi, ms_no hi]; simp]
  rw [← Finset.prod_coe_sort, ← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [U, dif_pos (e j).2, Subtype.coe_eta, Equiv.symm_apply_apply, ms_ev (e j).2]

theorem cube_ac {N : ℕ} {p : (Fin N → ℝ) → Prop} (h : ∀ᵐ r, p r) : ∀ᵐ r ∂cube Z N, p r := by
  have : cube Z N = (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc 0 Z.β) := by
    rw [volume_pi, Measure.restrict_pi_pi]; rfl
  rw [this]; exact ae_restrict_of_ae h

/-- an event time differs from all other times -/
theorem no_tie (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) :
    ∀ᵐ r ∂nu fun i => Z.ms (mask x s i), ∀ i ∈ Ev x s, ∀ j ∈ s, i ≠ j →
      Z.tm (mask x s i) (V84Z.quad ℝ r i) ≠ Z.tm (mask x s j) (V84Z.quad ℝ r j) := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro hi
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro hj
  rw [ae_all_iff]; intro hn
  have ti : ∀ k ∈ Ev x s, ∀ r, Z.tm (mask x s k) r = r := fun k hk r => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    rw [mask, if_pos h1]
    cases hx : x k with
    | inl a => rw [hx] at h2; exact h2.elim
    | inr e => rfl
  by_cases hj' : j ∈ Ev x s
  · have h := cube_ac (Z := Z) (tie_null (a := e.symm ⟨i,hi⟩) (b := e.symm ⟨j,hj'⟩) fun h => hn (congrArg Subtype.val (e.symm.injective h)))
    rw [← pick_map s e] at h
    filter_upwards [ae_of_ae_map (pick_meas s e).aemeasurable h] with r hr
    simp only [pick, Equiv.apply_symm_apply] at hr
    rwa [ti i hi, ti j hj']
  · have hc : ∃ c, ∀ r, Z.tm (mask x s j) r = c := by
      rw [mask, if_pos hj]
      cases hx : x j with
      | inl a => exact ⟨Z.s a.1, fun _ => rfl⟩
      | inr e => exact absurd (Finset.mem_filter.2 ⟨hj, by rw [hx]; trivial⟩) hj'
    obtain ⟨c, hc⟩ := hc
    have h : ∀ᵐ t ∂Z.ms (mask x s i), t ≠ c := by rw [ms_ev hi]; exact ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [nu_ae (μ := fun i => Z.ms (mask x s i)) i h] with r hr
    rwa [ti i hi, hc]

/-- **one bijection gives the exact coefficient** -/
theorem int_qo (hZ : Z.Ok) (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) :
    ∫ r, G Z x N (qo x s e) r ∂cube Z N = zex Z (mask x s) := by
  have gm := (G_int (x := x) hZ N (qo x s e)).aestronglyMeasurable
  rw [← pick_map s e] at gm ⊢
  rw [integral_map (pick_meas s e).aemeasurable gm]
  unfold zex
  refine integral_congr_ae ?_
  filter_upwards [no_tie (Z := Z) s e] with r hr
  let f : Fin 4 → Fin (4+N) := fun i => if h : i ∈ Ev x s then Fin.natAdd 4 (e.symm ⟨i,h⟩) else Fin.castAdd N i
  have fe : ∀ j, f (e j) = Fin.natAdd 4 j := fun j => by simp only [f, dif_pos (e j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have tt : ∀ j ∈ s, tn Z x N (pick s e r) (f j) = Z.tm (mask x s j) (V84Z.quad ℝ r j) := fun j hj => by
    by_cases h : j ∈ Ev x s
    · simp only [f, dif_pos h, tn, Fin.append_right, pick, Equiv.apply_symm_apply]
      rw [mask, if_pos hj]
      have h2 := (Finset.mem_filter.1 h).2
      cases hx : x j with
      | inl a => rw [hx] at h2; exact h2.elim
      | inr e => rfl
    · simp only [f, dif_neg h, tn, Fin.append_left]
      rw [mask, if_pos hj, bt]
      cases hx : x j with
      | inl a => rfl
      | inr e => exact absurd (Finset.mem_filter.2 ⟨hj, by rw [hx]; trivial⟩) h
  unfold G
  refine lord_sub hZ.herm Z.β (S := s.image f) (S' := s) f (fun p hp => ?_) (fun i hi => ?_) (fun i => ?_) (fun j hj => ?_) tt ?_
  · revert hp
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · intro hp
      simp only [Bq, qo, Fin.append_left]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hp (Finset.mem_image.2 ⟨i, h1, ?_⟩)
      simp only [f, dif_neg fun h : i ∈ Ev x s => h2 (Finset.mem_filter.1 h).2]
    · intro hp
      exact (hp (Finset.mem_image.2 ⟨(e j : Fin 4), (Finset.mem_filter.1 (e j).2).1, fe j⟩)).elim
  · rw [mask, if_neg hi]; rfl
  · simp only [Finset.mem_image]
  · by_cases h : j ∈ Ev x s
    · simp only [f, dif_pos h, Bq, qo, Fin.append_right, pick, Equiv.apply_symm_apply]
      rw [mask, if_pos hj, Ob]
      have h2 := (Finset.mem_filter.1 h).2
      cases hx : x j with
      | inl a => rw [hx] at h2; exact h2.elim
      | inr e => rfl
    · have h2 : ¬ isE (x j) := fun h2 => h (Finset.mem_filter.2 ⟨hj, h2⟩)
      simp only [f, dif_neg h, Bq, qo, Fin.append_left]
      rw [if_pos ⟨hj, h2⟩, mask, if_pos hj]
      simp only [if_true, Bb]
      cases hx : x j with
      | inl a => rfl
      | inr e => rw [hx] at h2; exact absurd trivial h2
  · intro i hi j hj h
    rw [key_lt] at h ⊢
    rw [tt i hi, tt j hj]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      have ni : i ∉ Ev x s := fun h => hr i h j hj h2.ne h1
      have nj : j ∉ Ev x s := fun h => hr j h i hi h2.ne' h1.symm
      simp only [f, dif_neg ni, dif_neg nj]
      exact h2

theorem D_term_eq (hZ : Z.Ok) (N : ℕ) (s : Finset (Fin 4)) :
    D s (term Z x N) 0 = if N = (Ev x s).card then zex Z (mask x s) else 0 := by
  rw [D_term hZ]
  have h : (∑ q : Fin (4+N) → Option (Fin 4), if Good s q then ∫ r, G Z x N q r ∂cube Z N else 0) =
      ∑ e : Fin N ≃ Ev x s, zex Z (mask x s) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (qo x s (N := N)))), Finset.sum_image fun a _ b _ h => qo_inj s h]
    · exact Finset.sum_congr rfl fun e _ => by rw [if_pos (qo_good s e), int_qo hZ s e]
    · intro q _ hq
      split_ifs with hg
      · have : ∀ r, G Z x N q r = 0 := fun r => by
          by_contra hr
          obtain ⟨e, he⟩ := good_ex hg ⟨r, hr⟩
          exact hq (Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩)
        simp [this]
      · rfl
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs with hN
  · have c : Fintype.card (Fin N ≃ Ev x s) = N.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hN])), Fintype.card_fin]
    have : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    rw [c, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
  · have : IsEmpty (Fin N ≃ Ev x s) := ⟨fun e => hN (by simpa using Fintype.card_congr e)⟩
    simp

/-! ## convergence -/
theorem y_le {y : Fld} (hy : y ∈ Bl 1) (k : Fin 4) : ‖y k‖ ≤ 1 :=
  (norm_le_pi_norm y k).trans (by simpa using (mem_ball_zero_iff.1 hy).le)

theorem cube_mass (hZ : Z.Ok) (N : ℕ) : (cube Z N).real Set.univ = Z.β ^ N := by
  unfold cube Measure.real
  rw [Measure.pi_univ]
  simp [ENNReal.toReal_ofReal hZ.pos.le]

theorem term_bd (hZ : Z.Ok) : ∃ K L : ℝ, ∀ N, ∀ y ∈ Bl 1, ‖term Z x N y‖ ≤ K * (L ^ N / N.factorial) := by
  obtain ⟨K, C, hK, hC, h⟩ := lord_bd hZ.herm Z.β
  choose c hc using fun k a b => (Ob_ok (Z := Z) (x := x) hZ k a b).2
  let m0 : ℝ := ∑ i, ∑ a, ∑ b, (‖(1 : Matrix n n ℂ) a b‖ + ‖Bb Z x i a b‖)
  let m1 : ℝ := ∑ a, ∑ b, ∑ k, c k a b
  have b0 : ∀ y ∈ Bl 1, ∀ i, mn (1 + y i • Bb Z x i) ≤ m0 := fun y hy i => by
    refine (mn_ent _ (C := fun a b => ‖(1 : Matrix n n ℂ) a b‖ + ‖Bb Z x i a b‖) fun a b => ?_).trans
      (Finset.single_le_sum (f := fun i => ∑ a, ∑ b, (‖(1 : Matrix n n ℂ) a b‖ + ‖Bb Z x i a b‖)) (fun _ _ => by positivity) (Finset.mem_univ i))
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (y_le hy i)
  have b1 : ∀ y ∈ Bl 1, ∀ r, mn (∑ k, y k • Ob Z x k r) ≤ m1 := fun y hy r => by
    refine mn_ent _ fun a b => ?_
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (y_le hy k)).trans (hc k a b r)
  have m00 : 0 ≤ m0 := by positivity
  have m10 : 0 ≤ m1 := (mn_nn _).trans (b1 0 (Metric.mem_ball_self one_pos) 0)
  refine ⟨K * (C * m0) ^ 4, C * m1 * Z.β, fun N y hy => ?_⟩
  have hI : ‖∫ r, lord Z.β Z.Y (An Z x y N r) (tn Z x N r) ∂cube Z N‖ ≤ (K * ((C * m0) ^ 4 * (C * m1) ^ N)) * (cube Z N).real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [cube_ae (Z := Z)] with r hr
    refine (h _ _ _ (tn_ok hZ hr)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [Fin.prod_univ_add]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => mul_nonneg hC (mn_nn _)) (by positivity)
    · refine (Finset.prod_le_prod (fun _ _ => mul_nonneg hC (mn_nn _)) fun i _ => show _ ≤ C * m0 from ?_).trans (by simp)
      simp only [An, Fin.append_left]; exact mul_le_mul_of_nonneg_left (b0 y hy i) hC
    · refine (Finset.prod_le_prod (fun _ _ => mul_nonneg hC (mn_nn _)) fun i _ => show _ ≤ C * m1 from ?_).trans (by simp)
      simp only [An, Fin.append_right]; exact mul_le_mul_of_nonneg_left (b1 y hy _) hC
  unfold term
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [cube_mass hZ] at hI
  calc _ ≤ (N.factorial : ℝ)⁻¹ * ((K * ((C * m0) ^ 4 * (C * m1) ^ N)) * Z.β ^ N) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [mul_pow (C * m1)]; ring

/-- **(A1)** -/
theorem psi_jet (hZ : Z.Ok) (x : Fin 4 → Coord T X E) : Tj x 1 (psi Z x) (zex Z) := by
  obtain ⟨K, L, h⟩ := term_bd (x := x) hZ
  have t := (Tj.tsum (x := x) one_pos (F := term Z x) (J := fun N => ofF (term Z x N)) (fun N => Tj.of (term_hol hZ N 1)) h
    ((Real.summable_pow_div_factorial L).mul_left K)).1
  refine ⟨t.hol, fun s => (t.cf s).trans ?_⟩
  have e : ∀ N, (ofF (term Z x N) : Jet (Coord T X E)) (mask x s) = if N = (Ev x s).card then zex Z (mask x s) else 0 := fun N => by
    rw [← D_term_eq hZ]; exact ((Tj.of (x := x) (term_hol hZ N 1)).cf s).symm
  unfold sumJ
  simp only [e]
  exact tsum_ite_eq _ _

/-- the series of the ordered trace converges absolutely, uniformly for strengths below 1 -/
theorem psi_sum (hZ : Z.Ok) {y : Fld} (hy : y ∈ Bl 1) : Summable fun N => ‖term Z x N y‖ := by
  obtain ⟨K, L, h⟩ := term_bd (x := x) hZ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => h N y hy) ((Real.summable_pow_div_factorial L).mul_left K)
#print axioms psi_jet
#print axioms psi_sum
end FH.W15
