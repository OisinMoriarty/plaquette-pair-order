/-
FH.PB_Basis: **the site basis of A.4 exists for good local data** (`sbas_exists`): simultaneous diagonalisation, over the reals, of `h⁽¹⁾+h⁽²⁾`, `𝒮_x`, the up count and the down count on `Loc × Loc` (65536-dimensional), with the four vectors (A15) in the basis.
The four vectors are put into the basis with a fifth commuting operator `Σ_a (a+1) |w_a⟩⟨w_a|`; the vectors with `𝒮_x = -1` are multiplied by `i` at the end (last sentence of A.4). The gap of Lemma A.1 is not needed.
The local Mathlib has no built spectral theorem for real symmetric operators, so the joint eigenbasis (`joint_basis`) is proved here. No axioms, no `sorry`.
-/
import FH.PB_Pref
import FH.HX_Gap
open scoped RealInnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PB
section spec
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
lemma exists_eigenR [Nontrivial V] (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) : ∃ (l : ℝ) (v : V), ‖v‖ = 1 ∧ T v = l • v := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨w, hw⟩ := exists_ne (0:V)
  have hne : (Metric.sphere (0:V) 1).Nonempty := ⟨(‖w‖⁻¹) • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn hne (f := fun x => ⟪T x, x⟫) (hTc.inner continuous_id).continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv
  set l := ⟪T v, v⟫ with hl
  refine ⟨l, v, hv1, ?_⟩
  have form : ∀ x, l * ‖x‖^2 ≤ ⟪T x, x⟫ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := hmin (show (‖x‖⁻¹) • x ∈ Metric.sphere (0:V) 1 by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
    change l ≤ ⟪T ((‖x‖⁻¹) • x), (‖x‖⁻¹) • x⟫ at h
    rw [map_smul, inner_smul_left, inner_smul_right] at h; simp only [conj_trivial] at h
    calc l * ‖x‖^2 ≤ (‖x‖⁻¹ * (‖x‖⁻¹ * ⟪T x, x⟫)) * ‖x‖^2 := by gcongr
      _ = _ := by field_simp
  let S : V := T v - l • v
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ⟪S, S⟫ + t^2 * (⟪T S, S⟫ - l * ‖S‖^2) := fun t => by
    have h := form (v + t • S)
    have e1 : ⟪T (v + t • S), v + t • S⟫ = l + 2 * t * ⟪T v, S⟫ + t^2 * ⟪T S, S⟫ := by
      have : ⟪T S, v⟫ = ⟪T v, S⟫ := by rw [hT S v, real_inner_comm]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, this, ← hl]; ring
    have e2 : ‖v + t • S‖^2 = 1 + 2 * t * ⟪v, S⟫ + t^2 * ‖S‖^2 := by
      rw [norm_add_sq_real, hv1, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have e3 : ⟪S, S⟫ = ⟪T v, S⟫ - l * ⟪v, S⟫ := by
      show ⟪T v - l • v, S⟫ = _; rw [inner_sub_left, inner_smul_left]; simp
    rw [e1, e2] at h; rw [e3]; linarith
  have : ⟪S, S⟫ = 0 := by
    set a := ⟪S, S⟫
    set c := ⟪T S, S⟫ - l * ‖S‖^2
    have a0 : 0 ≤ a := real_inner_self_nonneg
    have c0 : 0 ≤ c := by have := form S; simp only [c]; linarith
    by_contra hne
    have ap : 0 < a := lt_of_le_of_ne a0 (Ne.symm hne)
    have h := key (-(a/(c+1)))
    have e : 2 * (-(a/(c+1))) * a + (-(a/(c+1)))^2 * c = - (a^2 * (c+2)) / (c+1)^2 := by field_simp; ring
    rw [e] at h
    have : - (a^2 * (c+2)) / (c+1)^2 < 0 := by
      apply div_neg_of_neg_of_pos <;> [skip; positivity]
      have : 0 < a^2 * (c+2) := by positivity
      linarith
    linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
/-- a joint eigenvector in an invariant subspace -/
lemma joint_vec {ι : Type*} (T : ι → V →ₗ[ℝ] V) (hT : ∀ i, (T i).IsSymmetric) (hC : ∀ i j v, T i (T j v) = T j (T i v)) (l : List ι) : ∀ W : Submodule ℝ V, W ≠ ⊥ → (∀ i, ∀ v ∈ W, T i v ∈ W) →
    ∃ v ∈ W, ‖v‖ = 1 ∧ ∀ i ∈ l, ∃ c : ℝ, T i v = c • v := by
  induction l with
  | nil =>
    intro W hW _
    obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨(‖w‖⁻¹) • w, W.smul_mem _ hw, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)], by simp⟩
  | cons a l ih =>
    intro W hW inv
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨c, v, hv, e⟩ := exists_eigenR ((T a).restrict (inv a)) ((hT a).restrict_invariant (inv a))
    let W' : Submodule ℝ V := W ⊓ LinearMap.ker (T a - c • LinearMap.id)
    have mem : ∀ x, x ∈ W' ↔ x ∈ W ∧ T a x = c • x := fun x => by simp [W', Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
    have e' : T a v = c • (v : V) := congrArg Subtype.val e
    have n0 : (v : V) ≠ 0 := fun h => by
      have : ‖(v : V)‖ = 1 := hv
      rw [h, norm_zero] at this; exact zero_ne_one this
    obtain ⟨x, hx, h1, h2⟩ := ih W' (fun h => n0 ((Submodule.eq_bot_iff _).1 h v ((mem v).2 ⟨v.2, e'⟩))) fun i x hx => by
      rw [mem] at hx ⊢; exact ⟨inv i x hx.1, by rw [hC, hx.2, map_smul]⟩
    rw [mem] at hx
    refine ⟨x, hx.1, h1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨c, hx.2⟩
    · exact h2 i hi
/-- **a joint orthonormal eigenbasis** of commuting symmetric operators -/
theorem joint_basis {ι : Type*} [Fintype ι] (T : ι → V →ₗ[ℝ] V) (hT : ∀ i, (T i).IsSymmetric) (hC : ∀ i j v, T i (T j v) = T j (T i v)) : ∀ n ≤ Module.finrank ℝ V,
    ∃ v : Fin n → V, Orthonormal ℝ v ∧ ∀ k i, ∃ c : ℝ, T i (v k) = c • v k := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0⟩, fun k => k.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨v, ho, he⟩ := ih (by omega)
    set U := Submodule.span ℝ (Set.range v)
    have hU : Uᗮ ≠ ⊥ := fun h => by
      have h1 := finrank_span_eq_card ho.linearIndependent
      have h2 : U = ⊤ := Submodule.orthogonal_eq_bot_iff.1 h
      rw [show Submodule.span ℝ (Set.range v) = ⊤ from h2, finrank_top, Fintype.card_fin] at h1
      omega
    have mU : ∀ x, x ∈ Uᗮ ↔ ∀ k, ⟪v k, x⟫ = 0 := fun x => by
      rw [Submodule.mem_orthogonal]
      constructor
      · exact fun h k => h _ (Submodule.subset_span ⟨k, rfl⟩)
      · intro h u hu
        induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨k, rfl⟩ := hu; exact h k
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    obtain ⟨x, hx, h1, h2⟩ := joint_vec T hT hC Finset.univ.toList Uᗮ hU fun i x hx => by
      rw [mU] at hx ⊢; intro k
      obtain ⟨c, hc⟩ := he k i
      rw [← hT i, hc, inner_smul_left, hx, mul_zero]
    rw [mU] at hx
    refine ⟨Fin.snoc (α := fun _ => V) v x, ⟨fun k => ?_, fun k k' hk => ?_⟩, fun k => ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact h1
      · rw [Fin.snoc_castSucc]; exact ho.1 k
    · revert hk
      refine Fin.lastCases ?_ (fun k => ?_) k <;> refine Fin.lastCases ?_ (fun k' => ?_) k'
      · exact fun h => absurd rfl h
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]; exact hx k'
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hx k
      · intro h; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ho.2 fun h' => h (by rw [h'])
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · intro i; rw [Fin.snoc_last]; exact h2 i (by simp)
      · rw [Fin.snoc_castSucc]; exact he k
end spec

/-! ## matrices -/
section mat
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
lemma dot_symm {M : Matrix n n ℝ} (h : Mᵀ = M) (x y : n → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h]
/-- **joint eigenbasis for matrices** -/
theorem joint_mat (M : ι → Matrix n n ℝ) (hM : ∀ i, (M i)ᵀ = M i) (hC : ∀ i j, M i * M j = M j * M i) :
    ∃ v : n → n → ℝ, (∀ k k', v k ⬝ᵥ v k' = if k = k' then 1 else 0) ∧ ∀ k i, ∃ c : ℝ, M i *ᵥ v k = c • v k := by
  let T : ι → EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := fun i => Matrix.toEuclideanLin (M i)
  have ap : ∀ i x, (T i x).ofLp = M i *ᵥ x.ofLp := fun i x => rfl
  have inn : ∀ x y : EuclideanSpace ℝ n, ⟪x, y⟫ = y.ofLp ⬝ᵥ x.ofLp := fun x y => by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  obtain ⟨v, ho, he⟩ := joint_basis T (fun i x y => by rw [inn, inn, ap, ap, ← dot_symm (hM i)])
    (fun i j v => by apply (WithLp.ofLp_injective 2); rw [ap, ap, ap, ap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC]) (Fintype.card n) (by rw [finrank_euclideanSpace])
  let e := Fintype.equivFin n
  refine ⟨fun k => (v (e k)).ofLp, fun k k' => ?_, fun k i => ?_⟩
  · rw [← inn, (orthonormal_iff_ite.1 ho)]
    simp only [e.injective.eq_iff, eq_comm]
  · obtain ⟨c, hc⟩ := he (e k) i
    exact ⟨c, by rw [← ap, hc]; rfl⟩
/-- **joint eigenbasis containing given joint eigenvectors** -/
theorem joint_with {m : ℕ} (M : ι → Matrix n n ℝ) (hM : ∀ i, (M i)ᵀ = M i) (hC : ∀ i j, M i * M j = M j * M i) (w : Fin m → n → ℝ) (hw : ∀ a a', w a ⬝ᵥ w a' = if a = a' then 1 else 0)
    (hE : ∀ i a, ∃ c : ℝ, M i *ᵥ w a = c • w a) :
    ∃ (v : n → n → ℝ) (lab : Fin m → n), Function.Injective lab ∧ (∀ k k', v k ⬝ᵥ v k' = if k = k' then 1 else 0) ∧ (∀ k i, ∃ c : ℝ, M i *ᵥ v k = c • v k) ∧ ∀ a, v (lab a) = w a := by
  classical
  let K : Matrix n n ℝ := ∑ a : Fin m, ((a : ℝ) + 1) • Matrix.vecMulVec (w a) (w a)
  have Kv : ∀ x, K *ᵥ x = ∑ a : Fin m, (((a : ℝ) + 1) * (w a ⬝ᵥ x)) • w a := fun x => by
    ext p; simp only [K, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
  have KT : Kᵀ = K := by
    ext p q; simp only [K, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have KM : ∀ i, M i * K = K * M i := fun i => by
    simp only [K, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨c, hc⟩ := hE i a
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hM, hc, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
  obtain ⟨v, ho, he⟩ := joint_mat (ι := Option ι) (fun o => o.elim K M) (by rintro (_ | i); exacts [KT, hM i]) (by rintro (_ | i) (_ | j); exacts [rfl, (KM j).symm, KM i, hC i j])
  -- expansion in the basis
  have ex : ∀ x : n → ℝ, (∀ k, v k ⬝ᵥ x = 0) → x = 0 := fun x hx => by
    let B : Matrix n n ℝ := fun k p => v k p
    have h1 : B * Bᵀ = 1 := by ext k k'; rw [Matrix.one_apply]; exact ho k k'
    have h2 : Bᵀ * B = 1 := Matrix.mul_eq_one_comm.1 h1
    have h3 : B *ᵥ x = 0 := funext hx
    rw [← Matrix.one_mulVec x, ← h2, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
  have key : ∀ a, ∃ k, ∃ s : ℝ, s * s = 1 ∧ v k = s • w a := fun a => by
    have w0 : w a ≠ 0 := fun h => by have := hw a a; rw [h] at this; simp at this
    obtain ⟨k, hk⟩ : ∃ k, v k ⬝ᵥ w a ≠ 0 := by by_contra h; push_neg at h; exact w0 (ex _ h)
    obtain ⟨c, hc⟩ := he k none
    change K *ᵥ v k = c • v k at hc
    have ip : ∀ b, w b ⬝ᵥ (K *ᵥ v k) = ((b : ℝ) + 1) * (w b ⬝ᵥ v k) := fun b => by
      rw [Kv, dotProduct_sum, Finset.sum_eq_single b]
      · rw [dotProduct_smul, hw, if_pos rfl, smul_eq_mul, mul_one]
      · intro b' _ h; rw [dotProduct_smul, hw, if_neg h.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc' : ∀ b, c * (w b ⬝ᵥ v k) = ((b : ℝ) + 1) * (w b ⬝ᵥ v k) := fun b => by rw [← ip b, hc, dotProduct_smul, smul_eq_mul]
    have hk' : w a ⬝ᵥ v k ≠ 0 := by rwa [dotProduct_comm]
    have ca : c = (a : ℝ) + 1 := mul_right_cancel₀ hk' (hc' a)
    have oth : ∀ b, b ≠ a → w b ⬝ᵥ v k = 0 := fun b hb => by
      by_contra h
      have := mul_right_cancel₀ h (hc' b)
      rw [ca] at this
      exact hb (Fin.ext (by have h' : (a : ℝ) = (b : ℝ) := by linarith
                            exact_mod_cast h'.symm))
    have e : v k = (w a ⬝ᵥ v k) • w a := by
      have h1 := Kv (v k)
      rw [hc, Finset.sum_eq_single a (fun b _ hb => by rw [oth b hb, mul_zero, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ca, MulAction.mul_smul] at h1
      exact smul_right_injective _ (by positivity : (a : ℝ) + 1 ≠ 0) h1
    refine ⟨k, w a ⬝ᵥ v k, ?_, e⟩
    have h1 := ho k k
    rw [if_pos rfl, e, smul_dotProduct, dotProduct_smul, hw, if_pos rfl] at h1
    simpa using h1
  choose lab s hs hl using key
  have inj : Function.Injective lab := fun a b h => by
    by_contra hne
    have e : s a • w a = s b • w b := by rw [← hl, ← hl, h]
    have := congrArg (fun x => w a ⬝ᵥ x) e
    simp only [dotProduct_smul, hw, if_neg hne, if_true, smul_eq_mul, mul_one, mul_zero] at this
    have h1 := hs a; rw [this] at h1; simp at h1
  let σ : n → ℝ := fun k => if h : ∃ a, lab a = k then s h.choose else 1
  have σl : ∀ a, σ (lab a) = s a := fun a => by
    have h : ∃ b, lab b = lab a := ⟨a, rfl⟩
    simp only [σ, dif_pos h]; rw [inj h.choose_spec]
  have σσ : ∀ k, σ k * σ k = 1 := fun k => by simp only [σ]; split_ifs with h <;> [exact hs _; norm_num]
  refine ⟨fun k => σ k • v k, lab, inj, fun k k' => ?_, fun k i => ?_, fun a => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, ho]
    split_ifs with h
    · subst h; simpa using σσ k
    · simp
  · obtain ⟨c, hc⟩ := he k (some i)
    change M i *ᵥ v k = c • v k at hc
    exact ⟨c, by rw [Matrix.mulVec_smul, hc, smul_comm]⟩
  · show σ (lab a) • v (lab a) = _
    rw [σl, hl, smul_smul, hs, one_smul]
end mat

/-! ## the site basis -/
section site
open Matrix FH.HI FH.HR FH.HX FH.PA
variable {D : Local} (hD : D.Good)
/-- `h` of one plaquette, real -/
def hr (D : Local) : Matrix Loc Loc ℝ := fun a b => (hl D a b).re
lemma hl_ent (a b : Loc) : D.hx o1 () (fun _ => a) (fun _ => b) = hl D a b := by rw [hx_emb, emb_unit]
lemma hl_real (a b : Loc) : hl D a b = (hr D a b : ℂ) := by
  have h := hx_RM D o1 () (fun _ => a) fun _ => b
  rw [hl_ent] at h; exact (Complex.conj_eq_iff_re.1 h).symm
lemma hr_symm (a b : Loc) : hr D a b = hr D b a := by
  have h := congrFun (congrFun (hl_herm (D := D)) a) b
  rw [Matrix.conjTranspose_apply] at h
  unfold hr; rw [← h]; simp
lemma hr_cons {a b : Loc} (h : hr D a b ≠ 0) : nup a = nup b ∧ ndn a = ndn b := by
  have h1 : D.hx o1 () (fun _ => a) (fun _ => b) ≠ 0 := by rw [hl_ent, hl_real]; exact_mod_cast h
  have := Cons.entry (hx_cons (D := D) o1 ()) h1
  rw [cc2, cc2, Prod.mk.injEq] at this
  simpa [HI.cnt] using this
lemma pL_ud (a : Loc) : pL a = nup a + ndn a := nocc_split a
include hD in
lemma hr_v (a : Bool) (p : Loc) : ∑ q, hr D p q * vv D a q = 0 := by
  have h := congrArg (fun w : Vec Loc => w.ofLp p) (hl_v hD a)
  change (act (hl D) (lv (vv D a))) p = 0 at h
  rw [act_apply] at h
  have : ((∑ q, hr D p q * vv D a q : ℝ) : ℂ) = 0 := by
    rw [← h]; push_cast; exact Finset.sum_congr rfl fun q _ => by rw [hl_real]; rfl
  exact_mod_cast this
abbrev LL := Loc × Loc
def sg (p : LL) : ℝ := (-1) ^ (pL p.1 * pL p.2)
lemma sg_sw (p : LL) : sg p.swap = sg p := by unfold sg; rw [mul_comm]; rfl
lemma sg_sq (p : LL) : sg p * sg p = 1 := by unfold sg; rw [← mul_pow]; norm_num
/-- the four operators: `h⁽¹⁾+h⁽²⁾`, `𝒮_x`, counts -/
def Hm (D : Local) : Matrix LL LL ℝ := fun p q => (if p.2 = q.2 then hr D p.1 q.1 else 0) + if p.1 = q.1 then hr D p.2 q.2 else 0
def Sm : Matrix LL LL ℝ := fun p q => if q = p.swap then sg p else 0
def Um' : Matrix LL LL ℝ := diagonal fun p => (nup p.1 + nup p.2 : ℝ)
def Nm' : Matrix LL LL ℝ := diagonal fun p => (ndn p.1 + ndn p.2 : ℝ)
lemma Hm_app (u : LL → ℝ) (p : LL) : (Hm D *ᵥ u) p = ∑ q : Loc, (hr D p.1 q * u (q, p.2) + hr D p.2 q * u (p.1, q)) := by
  simp only [Matrix.mulVec, dotProduct, Hm, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_; simp
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_; simp
lemma Sm_app (u : LL → ℝ) (p : LL) : (Sm *ᵥ u) p = sg p * u p.swap := by
  simp [Matrix.mulVec, dotProduct, Sm, ite_mul]
lemma Hm_ne {p q : LL} (h : Hm D p q ≠ 0) : nup p.1 + nup p.2 = nup q.1 + nup q.2 ∧ ndn p.1 + ndn p.2 = ndn q.1 + ndn q.2 ∧ sg p = sg q := by
  have : (p.2 = q.2 ∧ hr D p.1 q.1 ≠ 0) ∨ (p.1 = q.1 ∧ hr D p.2 q.2 ≠ 0) := by
    by_contra hc; push_neg at hc
    apply h; unfold Hm
    have a1 : (if p.2 = q.2 then hr D p.1 q.1 else 0) = 0 := by split_ifs with h <;> [exact hc.1 h; rfl]
    have a2 : (if p.1 = q.1 then hr D p.2 q.2 else 0) = 0 := by split_ifs with h <;> [exact hc.2 h; rfl]
    rw [a1, a2, add_zero]
  rcases this with ⟨e, h⟩ | ⟨e, h⟩ <;> obtain ⟨h1, h2⟩ := hr_cons h <;> refine ⟨by rw [h1, e], by rw [h2, e], ?_⟩ <;> unfold sg <;> rw [pL_ud, pL_ud, pL_ud, pL_ud, h1, h2, e]
lemma Hm_sw (p q : LL) : Hm D p.swap q.swap = Hm D p q := by unfold Hm; rw [add_comm]; rfl
lemma mops_symm : ∀ i : Fin 4, (![Hm D, Sm, Um', Nm'] i)ᵀ = ![Hm D, Sm, Um', Nm'] i := by
  intro i; fin_cases i
  · ext p q; show Hm D q p = Hm D p q; unfold Hm; simp only [hr_symm q.1, hr_symm q.2, eq_comm]
  · ext p q; show Sm q p = Sm p q; unfold Sm
    by_cases h : q = p.swap
    · subst h; simp [sg_sw]
    · rw [if_neg h, if_neg]; intro h'; apply h; rw [h', Prod.swap_swap]
  · exact diagonal_transpose _
  · exact diagonal_transpose _
lemma HS : Hm D * Sm = Sm * Hm D := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single q.swap, Finset.sum_eq_single p.swap]
  · show Hm D p q.swap * (if q = q.swap.swap then sg q.swap else 0) = (if p.swap = p.swap then sg p else 0) * Hm D p.swap q
    rw [if_pos (by simp), if_pos rfl, ← Hm_sw p.swap q, Prod.swap_swap]
    by_cases h : Hm D p q.swap = 0
    · rw [h]; ring
    · rw [(Hm_ne h).2.2]; ring
  · intro r _ h; show (if r = p.swap then sg p else 0) * _ = 0; rw [if_neg h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ h; show _ * (if q = r.swap then sg r else 0) = 0; rw [if_neg, mul_zero]; intro h'; apply h; rw [h', Prod.swap_swap]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma Hd (f : LL → ℝ) (hf : ∀ p q, Hm D p q ≠ 0 → f p = f q) : Hm D * diagonal f = diagonal f * Hm D := by
  ext p q; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : Hm D p q = 0
  · rw [h]; ring
  · rw [hf p q h]; ring
lemma Sd (f : LL → ℝ) (hf : ∀ p, f p.swap = f p) : Sm * diagonal f = diagonal f * Sm := by
  ext p q; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; unfold Sm
  split_ifs with h
  · rw [h, hf]; ring
  · ring
lemma mops_comm : ∀ i j : Fin 4, ![Hm D, Sm, Um', Nm'] i * ![Hm D, Sm, Um', Nm'] j = ![Hm D, Sm, Um', Nm'] j * ![Hm D, Sm, Um', Nm'] i := by
  have a1 : Hm D * Um' = Um' * Hm D := Hd _ fun p q h => by exact_mod_cast (Hm_ne h).1
  have a2 : Hm D * Nm' = Nm' * Hm D := Hd _ fun p q h => by exact_mod_cast (Hm_ne h).2.1
  have a3 : Sm * Um' = Um' * Sm := Sd _ fun p => add_comm _ _
  have a4 : Sm * Nm' = Nm' * Sm := Sd _ fun p => add_comm _ _
  have a5 : Um' * Nm' = Nm' * Um' := by unfold Um' Nm'; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext p; ring
  intro i j; fin_cases i <;> fin_cases j
  exacts [rfl, HS, a1, a2, HS.symm, rfl, a3, a4, a1.symm, a3.symm, rfl, a5, a2.symm, a4.symm, a5.symm, rfl]
/-- the vectors (A15), without the factor `i` -/
def wA (D : Local) : Fin 4 → LL → ℝ := ![fun p => D.v2 p.1 * D.v2 p.2, fun p => D.v4 p.1 * D.v4 p.2, fun p => (Real.sqrt 2)⁻¹ * (D.v4 p.1 * D.v2 p.2 + D.v2 p.1 * D.v4 p.2), fun p => (Real.sqrt 2)⁻¹ * (D.v4 p.1 * D.v2 p.2 - D.v2 p.1 * D.v4 p.2)]
lemma s2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1/2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma dotp (a b c d : Loc → ℝ) : (fun p : LL => a p.1 * b p.2) ⬝ᵥ (fun p : LL => c p.1 * d p.2) = (∑ t, a t * c t) * ∑ t, b t * d t := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
def wB (D : Local) (a b : Bool) : LL → ℝ := fun p => vv D a p.1 * vv D b p.2
lemma wA_eq : wA D = ![wB D false false, wB D true true, (Real.sqrt 2)⁻¹ • (wB D true false + wB D false true), (Real.sqrt 2)⁻¹ • (wB D true false - wB D false true)] := rfl
include hD
lemma wB_dot (a b c d : Bool) : wB D a b ⬝ᵥ wB D c d = if a = c ∧ b = d then 1 else 0 := by
  unfold wB; rw [dotp, ovl hD, ovl hD]; by_cases h : a = c <;> by_cases h' : b = d <;> simp [h, h']
lemma wA_dot (i j : Fin 4) : wA D i ⬝ᵥ wA D j = if i = j then 1 else 0 := by
  have := s2
  rw [wA_eq]
  fin_cases i <;> fin_cases j <;> simp [wB_dot hD, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] <;> nlinarith
lemma vv_num (a : Bool) {s : Loc} (h : vv D a s ≠ 0) : nup s = (if a then 2 else 1) ∧ ndn s = if a then 2 else 1 := by
  cases a
  · exact hD.two s h
  · exact hD.four s h
lemma wB_H (a b : Bool) : Hm D *ᵥ wB D a b = 0 := by
  funext p; rw [Hm_app, Finset.sum_add_distrib]
  have e1 : ∑ q, hr D p.1 q * wB D a b (q, p.2) = (∑ q, hr D p.1 q * vv D a q) * vv D b p.2 := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by unfold wB; ring
  have e2 : ∑ q, hr D p.2 q * wB D a b (p.1, q) = (∑ q, hr D p.2 q * vv D b q) * vv D a p.1 := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by unfold wB; ring
  rw [e1, e2, hr_v hD, hr_v hD]; simp
lemma wB_S (a b : Bool) : Sm *ᵥ wB D a b = wB D b a := by
  funext p; rw [Sm_app]
  show sg p * (vv D a p.2 * vv D b p.1) = vv D b p.1 * vv D a p.2
  by_cases h : vv D a p.2 = 0
  · rw [h]; ring
  · have e : Even (pL p.2) := by
      rw [pL_ud, (vv_num hD a h).1, (vv_num hD a h).2]; cases a <;> decide
    unfold sg; rw [(e.mul_left _).neg_one_pow]; ring
lemma wB_dg (f : Loc → ℕ) (n : Bool → ℕ) (hf : ∀ a s, vv D a s ≠ 0 → f s = n a) (a b : Bool) : (diagonal fun p : LL => (f p.1 + f p.2 : ℝ)) *ᵥ wB D a b = ((n a + n b : ℝ)) • wB D a b := by
  funext p; rw [Matrix.mulVec_diagonal]; show _ = _ * _; unfold wB
  by_cases h : vv D a p.1 = 0
  · rw [h]; ring
  · by_cases h' : vv D b p.2 = 0
    · rw [h']; ring
    · rw [hf a _ h, hf b _ h']
lemma wA_H (a : Fin 4) : Hm D *ᵥ wA D a = (0:ℝ) • wA D a := by
  rw [wA_eq]; fin_cases a <;> simp [mulVec_smul, mulVec_add, mulVec_sub, wB_H hD]
lemma wA_S (a : Fin 4) : Sm *ᵥ wA D a = (if a = 3 then (-1:ℝ) else 1) • wA D a := by
  rw [wA_eq]; fin_cases a <;> simp [mulVec_smul, mulVec_add, mulVec_sub, wB_S hD, add_comm, ← smul_neg]
lemma wA_dg (f : Loc → ℕ) (n : Bool → ℕ) (hf : ∀ a s, vv D a s ≠ 0 → f s = n a) (a : Fin 4) : ∃ c : ℝ, (diagonal fun p : LL => (f p.1 + f p.2 : ℝ)) *ᵥ wA D a = c • wA D a := by
  rw [wA_eq]
  fin_cases a
  · exact ⟨_, wB_dg hD f n hf _ _⟩
  · exact ⟨_, wB_dg hD f n hf _ _⟩
  · refine ⟨n true + n false, ?_⟩
    show _ *ᵥ ((Real.sqrt 2)⁻¹ • (wB D true false + wB D false true)) = _ • ((Real.sqrt 2)⁻¹ • (wB D true false + wB D false true))
    rw [mulVec_smul, mulVec_add, wB_dg hD f n hf, wB_dg hD f n hf, smul_comm (_ + _ : ℝ), smul_add (_ + _ : ℝ), add_comm (n false : ℝ)]
  · refine ⟨n true + n false, ?_⟩
    show _ *ᵥ ((Real.sqrt 2)⁻¹ • (wB D true false - wB D false true)) = _ • ((Real.sqrt 2)⁻¹ • (wB D true false - wB D false true))
    rw [mulVec_smul, mulVec_sub, wB_dg hD f n hf, wB_dg hD f n hf, smul_comm (_ + _ : ℝ), smul_sub (_ + _ : ℝ), add_comm (n false : ℝ)]
omit hD
def lN : Letter → Fin 4 | .e => 0 | .d => 1 | .c => 2 | .s => 3
lemma lN_inj : Function.Injective lN := by intro a b h; cases a <;> cases b <;> first | rfl | (simp [lN] at h)
/-- **the site basis of A.4 exists** -/
theorem sbas_exists (hD : D.Good) : Nonempty (SBas D) := by
  classical
  obtain ⟨v, lab, inj, ho, he, hl⟩ := joint_with (ι := Fin 4) ![Hm D, Sm, Um', Nm'] mops_symm mops_comm (wA D) (wA_dot hD) (fun i a => by
    fin_cases i
    · exact ⟨_, wA_H hD a⟩
    · exact ⟨_, wA_S hD a⟩
    · exact wA_dg hD nup (fun a => if a then 2 else 1) (fun a s h => (vv_num hD a h).1) a
    · exact wA_dg hD ndn (fun a => if a then 2 else 1) (fun a s h => (vv_num hD a h).2) a)
  have v0 : ∀ k, ∃ p, v k p ≠ 0 := fun k => by
    by_contra h; push_neg at h
    have := ho k k; rw [show v k = 0 from funext h] at this; simp at this
  choose e he0 using fun k => he k 0
  choose t ht0 using fun k => he k 1
  have he' : ∀ k, Hm D *ᵥ v k = e k • v k := he0
  have ht : ∀ k p, sg p * v k p.swap = t k * v k p := fun k p => by have := congrFun (show Sm *ᵥ v k = t k • v k from ht0 k) p; rwa [Sm_app] at this
  have t1 : ∀ k, t k = 1 ∨ t k = -1 := fun k => by
    obtain ⟨p, hp⟩ := v0 k
    have h1 := ht k p; have h2 := ht k p.swap
    rw [Prod.swap_swap, sg_sw] at h2
    have : (t k * t k - 1) * v k p = 0 := by
      have h3 : sg p * (sg p * v k p) = v k p := by rw [← mul_assoc, sg_sq, one_mul]
      rw [h2] at h3
      have : t k * (t k * v k p) = v k p := by rw [← h1]; linarith
      linarith
    have := (mul_eq_zero.1 this).resolve_right hp
    rcases mul_eq_zero.1 (show (t k - 1) * (t k + 1) = 0 by linarith) with h | h
    · left; linarith
    · right; linarith
  have num : ∀ (f : Loc → ℕ) (_ : ∀ k, ∃ c : ℝ, (diagonal fun p : LL => (f p.1 + f p.2 : ℝ)) *ᵥ v k = c • v k), ∀ k p, v k p ≠ 0 → (f p.1 + f p.2 : ℤ) - 2 = (f (v0 k).choose.1 + f (v0 k).choose.2 : ℤ) - 2 := by
    intro f hf k p hp
    obtain ⟨c, hc⟩ := hf k
    have h : ∀ p, v k p ≠ 0 → (f p.1 + f p.2 : ℝ) = c := fun p hp => by
      have := congrFun hc p; rw [Matrix.mulVec_diagonal] at this; exact mul_right_cancel₀ hp this
    have h1 := (h p hp).trans (h _ (v0 k).choose_spec).symm
    have h2 : (f p.1 + f p.2 : ℤ) = f (v0 k).choose.1 + f (v0 k).choose.2 := by exact_mod_cast h1
    rw [h2]
  let ph : LL → ℂ := fun k => if t k = -1 then Complex.I else 1
  have phph : ∀ k, star (ph k) * ph k = 1 := fun k => by simp only [ph]; split_ifs <;> simp
  have tl : ∀ a, t (lab a) = if a = 3 then -1 else 1 := fun a => by
    obtain ⟨p, hp⟩ := v0 (lab a)
    have h1 := congrFun (show Sm *ᵥ v (lab a) = t (lab a) • v (lab a) from ht0 _) p
    rw [hl, wA_S hD] at h1; rw [hl] at hp
    exact (mul_right_cancel₀ hp h1).symm
  have pl : ∀ a, ph (lab a) = if a = 3 then Complex.I else 1 := fun a => by simp only [ph, tl]; by_cases h : a = 3 <;> simp only [h, if_true, if_false] <;> norm_num
  have en0 : ∀ a, e (lab a) = 0 := fun a => by
    obtain ⟨p, hp⟩ := v0 (lab a)
    have h1 := congrFun (he' (lab a)) p
    rw [hl, wA_H hD] at h1; rw [hl] at hp
    exact (mul_right_cancel₀ hp h1).symm
  refine ⟨{ Λ := LL, cardE := Equiv.refl (Loc × Loc), u := fun k p => ph k * (v k p : ℂ), ortho := fun i j => ?_, lab := fun a => lab (lN a), lab_inj := inj.comp lN_inj, he := fun p => ?_, hd := fun p => ?_, hc := fun p => ?_, hs := fun p => ?_, en := e, hen := fun i p => ?_, en0 := fun a => en0 _, nu' := fun k => (nup (v0 k).choose.1 + nup (v0 k).choose.2 : ℤ) - 2, nd' := fun k => (ndn (v0 k).choose.1 + ndn (v0 k).choose.2 : ℤ) - 2, hnu := fun i p h => num nup (fun k => he k 2) i p fun h' => h (by rw [h']; simp), hnd := fun i p h => num ndn (fun k => he k 3) i p fun h' => h (by simp [h']), od := fun k => decide (t k = -1), hod := fun i p => ?_, real := fun i p => ?_ }⟩
  · have e1 : ∑ p, star (ph i * (v i p : ℂ)) * (ph j * (v j p : ℂ)) = (star (ph i) * ph j) * ((v i ⬝ᵥ v j : ℝ) : ℂ) := by
      rw [dotProduct]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [star_mul', show star ((v i p : ℝ) : ℂ) = v i p from Complex.conj_ofReal _]; ring
    rw [e1, ho]; split_ifs with h
    · subst h; rw [phph]; simp
    · simp
  · show ph (lab 0) * (v (lab 0) p : ℂ) = _
    rw [pl, hl, if_neg (by decide), one_mul]; show ((D.v2 p.1 * D.v2 p.2 : ℝ) : ℂ) = _; push_cast; rfl
  · show ph (lab 1) * (v (lab 1) p : ℂ) = _
    rw [pl, hl, if_neg (by decide), one_mul]; show ((D.v4 p.1 * D.v4 p.2 : ℝ) : ℂ) = _; push_cast; rfl
  · show ph (lab 2) * (v (lab 2) p : ℂ) = _
    rw [pl, hl, if_neg (by decide), one_mul]; show (((Real.sqrt 2)⁻¹ * (D.v4 p.1 * D.v2 p.2 + D.v2 p.1 * D.v4 p.2) : ℝ) : ℂ) = _; push_cast; rfl
  · show ph (lab 3) * (v (lab 3) p : ℂ) = _
    rw [pl, hl, if_pos rfl]; show Complex.I * (((Real.sqrt 2)⁻¹ * (D.v4 p.1 * D.v2 p.2 - D.v2 p.1 * D.v4 p.2) : ℝ) : ℂ) = _; push_cast; ring
  · have h := congrFun (he' i) p
    rw [Hm_app] at h
    have h2 : ((∑ q : Loc, (hr D p.1 q * v i (q, p.2) + hr D p.2 q * v i (p.1, q)) : ℝ) : ℂ) = ((e i * v i p : ℝ) : ℂ) := by rw [h]; rfl
    push_cast at h2
    calc _ = ph i * ∑ q : Loc, ((hr D p.1 q : ℂ) * v i (q, p.2) + (hr D p.2 q : ℂ) * v i (p.1, q)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; rw [hl_ent, hl_ent, hl_real, hl_real]; ring
      _ = _ := by rw [h2]; ring
  · have h := ht i p
    have h2 : ((sg p * v i p.swap : ℝ) : ℂ) = ((t i * v i p : ℝ) : ℂ) := by rw [h]
    have e1 : (if decide (t i = -1) then (-1:ℂ) else 1) = ((t i : ℝ) : ℂ) := by
      rcases t1 i with h | h <;> rw [h] <;> norm_num
    rw [e1]; unfold sg at h2; push_cast at h2
    calc _ = ph i * ((-1) ^ (pL p.1 * pL p.2) * (v i p.swap : ℂ)) := by show _ * (ph i * _) = _; rw [← mul_assoc, mul_comm _ (ph i), mul_assoc]; rfl
      _ = _ := by rw [h2]; ring
  · simp only [ph, decide_eq_true_eq]; split_ifs <;> simp
end site
end FH.PB
#print axioms FH.PB.joint_with
#print axioms FH.PB.sbas_exists
