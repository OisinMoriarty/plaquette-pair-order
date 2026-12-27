/-
FH.I_Spec: finite-dimensional spectral calculus used by the files H_* and I_* (Parts H and I of the working text.md).
The local Mathlib has no built spectral theorem or matrix exponential, so both are built here from scratch.
`fcal hA f` is f(A) for a Hermitian matrix A.  No axioms, no `sorry`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped ComplexConjugate InnerProductSpace
open Matrix

noncomputable section
namespace FH.HI

/-! ## Spectral theorem -/
section Spec
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma re_inner_expand (S : V →ₗ[ℂ] V) (hS : S.IsSymmetric) (x y : V) (s : ℝ) :
    (⟪S (x + (s:ℂ) • y), x + (s:ℂ) • y⟫_ℂ).re
      = (⟪S x, x⟫_ℂ).re + 2 * s * (⟪S x, y⟫_ℂ).re + s^2 * (⟪S y, y⟫_ℂ).re := by
  have h1 : (⟪S y, x⟫_ℂ).re = (⟪S x, y⟫_ℂ).re := by
    rw [hS y x, ← inner_conj_symm]; simp only [Complex.conj_re]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, h1]
  ring

/-- A symmetric operator with nonnegative form kills every vector on which the form vanishes. -/
lemma eq_zero_of_form_zero (S : V →ₗ[ℂ] V) (hS : S.IsSymmetric) (h0 : ∀ x, 0 ≤ (⟪S x, x⟫_ℂ).re)
    (x : V) (hx : (⟪S x, x⟫_ℂ).re = 0) : S x = 0 := by
  by_contra hne
  have hpos : 0 < (⟪S x, S x⟫_ℂ).re := by
    have : (⟪S x, S x⟫_ℂ).re = ‖S x‖^2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (S x); simpa using this
    rw [this]; have := norm_pos_iff.mpr hne; positivity
  set a := (⟪S x, S x⟫_ℂ).re
  set b := (⟪S (S x), S x⟫_ℂ).re
  have hb : 0 ≤ b := h0 _
  have key := h0 (x + ((-(a/(b+1)) : ℝ):ℂ) • S x)
  rw [re_inner_expand S hS, hx] at key
  change 0 ≤ 0 + 2 * (-(a/(b+1))) * a + (-(a/(b+1)))^2 * b at key
  have hb1 : 0 < b + 1 := by linarith
  have e : 0 + 2 * (-(a/(b+1))) * a + (-(a/(b+1)))^2 * b = - (a^2 * (b+2)) / (b+1)^2 := by
    field_simp; ring
  rw [e] at key
  have : - (a^2 * (b+2)) / (b+1)^2 < 0 := by
    apply div_neg_of_neg_of_pos <;> [skip; positivity]
    have : 0 < a^2 * (b+2) := by positivity
    linarith
  linarith

lemma exists_eigen [FiniteDimensional ℂ V] [Nontrivial V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) :
    ∃ (l : ℝ) (v : V), ‖v‖ = 1 ∧ T v = (l:ℂ) • v := by
  haveI : ProperSpace V := FiniteDimensional.proper_rclike ℂ V
  have hc : IsCompact (Metric.sphere (0:V) 1) := isCompact_sphere _ _
  obtain ⟨w, hw⟩ := exists_ne (0:V)
  have hne : (Metric.sphere (0:V) 1).Nonempty :=
    ⟨((‖w‖:ℂ)⁻¹) • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hne
    (f := fun x => (⟪T x, x⟫_ℂ).re) (Complex.continuous_re.comp (hTc.inner continuous_id)).continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv
  set l := (⟪T v, v⟫_ℂ).re
  refine ⟨l, v, hv1, ?_⟩
  let S : V →ₗ[ℂ] V := T - (l:ℂ) • LinearMap.id
  have hSsym : S.IsSymmetric := by
    intro x y
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hT x y, Complex.conj_ofReal]
  have form : ∀ x, (⟪S x, x⟫_ℂ).re = (⟪T x, x⟫_ℂ).re - l * ‖x‖^2 := by
    intro x
    have h2 : (⟪x, x⟫_ℂ) = ((‖x‖^2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_smul_left, h2, Complex.conj_ofReal, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h0 : ∀ x, 0 ≤ (⟪S x, x⟫_ℂ).re := by
    intro x
    rw [form]
    by_cases hx : x = 0
    · simp [hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ((‖x‖:ℂ)⁻¹) • x ∈ Metric.sphere (0:V) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hn.ne']
    have := hmin hmem
    simp only [Set.mem_setOf_eq, map_smul, inner_smul_left, inner_smul_right] at this
    have e : (‖x‖:ℂ)⁻¹ * ((starRingEnd ℂ) ((‖x‖:ℂ)⁻¹) * ⟪T x, x⟫_ℂ)
        = (((‖x‖^2)⁻¹ : ℝ) : ℂ) * ⟪T x, x⟫_ℂ := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]; push_cast; ring
    rw [e, Complex.re_ofReal_mul] at this
    have h3 : l ≤ (‖x‖^2)⁻¹ * (⟪T x, x⟫_ℂ).re := this
    have h4 : l * ‖x‖^2 ≤ (⟪T x, x⟫_ℂ).re := by
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖x‖)
      have h6 : (‖x‖^2)⁻¹ * (⟪T x, x⟫_ℂ).re * ‖x‖^2 = (⟪T x, x⟫_ℂ).re := by field_simp
      linarith
    linarith
  have hz := eq_zero_of_form_zero S hSsym h0 v (by rw [form, hv1]; simp [l])
  have : T v - (l:ℂ) • v = 0 := by simpa [S] using hz
  exact sub_eq_zero.mp this

/-- Orthonormal eigenbasis of a symmetric operator. -/
theorem exists_eigenbasis [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) :
    ∃ (k : ℕ) (b : OrthonormalBasis (Fin k) ℂ V) (E : Fin k → ℝ), ∀ i, T (b i) = (E i : ℂ) • b i := by
  classical
  let P : ℕ → Prop := fun k => ∃ v : Fin k → V, Orthonormal ℂ v ∧ ∃ E : Fin k → ℝ, ∀ i, T (v i) = (E i : ℂ) • v i
  have hP0 : P 0 := ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  have hbd : ∀ k, P k → k ≤ Module.finrank ℂ V := by
    rintro k ⟨v, hv, -⟩
    simpa using hv.linearIndependent.fintype_card_le_finrank
  obtain ⟨k, hk, hmax⟩ : ∃ k, P k ∧ ¬ P (k+1) := by
    by_contra hcon
    push_neg at hcon
    have : ∀ k, P k := fun k => Nat.rec hP0 (fun k ih => hcon k ih) k
    exact absurd (hbd _ (this (Module.finrank ℂ V + 1))) (by omega)
  obtain ⟨v, hv, E, hE⟩ := hk
  set S := Submodule.span ℂ (Set.range v) with hS
  have hTS : ∀ x ∈ Sᗮ, T x ∈ Sᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, T x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      rw [← hT, hE, inner_smul_left, hx _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  have hbot : Sᗮ = ⊥ := by
    by_contra hne
    haveI : Nontrivial Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
    let T' : Sᗮ →ₗ[ℂ] Sᗮ := T.restrict hTS
    have hT' : T'.IsSymmetric := fun x y => hT x y
    obtain ⟨l, w, hw1, hw⟩ := exists_eigen T' hT'
    apply hmax
    have hw' : T (w:V) = (l:ℂ) • (w:V) := by
      have := congrArg (Subtype.val) hw; simpa [T'] using this
    have horth : ∀ i, ⟪v i, (w:V)⟫_ℂ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).mp w.2 _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨Fin.snoc v (w:V), ⟨?_, ?_⟩, Fin.snoc E l, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hw1
      · simpa using hv.1 j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [← inner_conj_symm, horth, map_zero]
      · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact horth i'
      · intro h; simp only [Fin.snoc_castSucc]; exact hv.2 (fun e => h (by rw [e]))
    · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hw'
      · simpa using hE j
  have htop : ⊤ ≤ S := by
    rw [top_le_iff]; exact (Submodule.orthogonal_eq_bot_iff).mp hbot
  exact ⟨k, OrthonormalBasis.mk hv htop, E, fun i => by simpa using hE i⟩
end Spec

/-! ## Matrices -/
section Mat
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hermitian matrices (the Mathlib file is not built here). -/
def Herm (A : Matrix n n ℂ) : Prop := Aᴴ = A

abbrev Vec (n : Type*) := EuclideanSpace ℂ n
/-- action of a matrix on a vector of the Hilbert space -/
def act (A : Matrix n n ℂ) (v : Vec n) : Vec n := toEuclideanLin A v
/-- operator norm -/
def opN (A : Matrix n n ℂ) : ℝ := ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖
/-- `⟨v, A v⟩` -/
def ev (v : Vec n) (A : Matrix n n ℂ) : ℂ := ⟪v, act A v⟫_ℂ

lemma act_apply (A : Matrix n n ℂ) (v : Vec n) (i : n) : act A v i = ∑ j, A i j * v j := by
  simp [act, toEuclideanLin_apply, mulVec, dotProduct]

lemma norm_act_le (A : Matrix n n ℂ) (v : Vec n) : ‖act A v‖ ≤ opN A * ‖v‖ :=
  (LinearMap.toContinuousLinearMap (toEuclideanLin A)).le_opNorm v

lemma opN_nonneg (A : Matrix n n ℂ) : 0 ≤ opN A := norm_nonneg _

lemma act_mul (A B : Matrix n n ℂ) (v : Vec n) : act (A * B) v = act A (act B v) := by
  ext i; simp only [act_apply, mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_assoc]

lemma act_add (A B : Matrix n n ℂ) (v : Vec n) : act (A + B) v = act A v + act B v := by
  simp [act]
lemma act_sub (A B : Matrix n n ℂ) (v : Vec n) : act (A - B) v = act A v - act B v := by
  simp [act]
lemma act_smul (c : ℂ) (A : Matrix n n ℂ) (v : Vec n) : act (c • A) v = c • act A v := by
  simp [act]
lemma act_vadd (A : Matrix n n ℂ) (v w : Vec n) : act A (v + w) = act A v + act A w := by
  simp [act]
lemma act_vsmul (A : Matrix n n ℂ) (c : ℂ) (v : Vec n) : act A (c • v) = c • act A v := by
  simp [act]
lemma act_one (v : Vec n) : act (1 : Matrix n n ℂ) v = v := by
  ext i; simp [act_apply, one_apply]

lemma inner_act (A : Matrix n n ℂ) (v w : Vec n) : ⟪act Aᴴ v, w⟫_ℂ = ⟪v, act A w⟫_ℂ := by
  simp only [PiLp.inner_apply, act_apply, RCLike.inner_apply, map_sum, map_mul,
    conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring

lemma inner_act_left (A : Matrix n n ℂ) (v w : Vec n) : ⟪act A v, w⟫_ℂ = ⟪v, act Aᴴ w⟫_ℂ := by
  rw [← inner_act, conjTranspose_conjTranspose]

/-- Spectral theorem for Hermitian matrices. -/
theorem spectral (A : Matrix n n ℂ) (hA : Herm A) :
    ∃ (U : Matrix n n ℂ) (E : n → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      A = U * diagonal (fun i => (E i : ℂ)) * Uᴴ := by
  have hs : (toEuclideanLin A).IsSymmetric := by
    intro v w
    have := inner_act A v w
    rw [show Aᴴ = A from hA] at this; exact this
  obtain ⟨k, b, E, hE⟩ := exists_eigenbasis _ hs
  have hk : k = Fintype.card n := by
    have := Module.finrank_eq_card_basis b.toBasis
    simpa using this.symm
  subst hk
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let U : Matrix n n ℂ := fun i j => b (e j) i
  have h1 : Uᴴ * U = 1 := by
    ext i j
    have := orthonormal_iff_ite.mp b.orthonormal (e i) (e j)
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simp only [mul_apply, conjTranspose_apply, U, one_apply]
    rw [show (∑ x, star (b (e i) x) * b (e j) x) = ∑ x, b (e j) x * (starRingEnd ℂ) (b (e i) x) from
      Finset.sum_congr rfl fun x _ => by rw [mul_comm]; rfl, this]
    simp [e.injective.eq_iff]
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.mp h1
  refine ⟨U, fun i => E (e i), h2, h1, ?_⟩
  have h3 : A * U = U * diagonal (fun i => ((E (e i) : ℝ) : ℂ)) := by
    ext i j
    have := congrArg (fun v : Vec n => v i) (hE (e j))
    rw [mul_diagonal]
    have h4 : act A (b (e j)) i = (E (e j) : ℂ) * b (e j) i := by simpa [act] using this
    rw [act_apply] at h4
    simp only [mul_apply, U]; rw [h4, mul_comm]
  rw [← h3, mul_assoc, h2, mul_one]

/-- chosen eigenvector matrix and eigenvalues -/
def eU (A : Matrix n n ℂ) (hA : Herm A) : Matrix n n ℂ := (spectral A hA).choose
def eE (A : Matrix n n ℂ) (hA : Herm A) : n → ℝ := (spectral A hA).choose_spec.choose
lemma eU_mul (A : Matrix n n ℂ) (hA : Herm A) : eU A hA * (eU A hA)ᴴ = 1 :=
  (spectral A hA).choose_spec.choose_spec.1
lemma eU_mul' (A : Matrix n n ℂ) (hA : Herm A) : (eU A hA)ᴴ * eU A hA = 1 :=
  (spectral A hA).choose_spec.choose_spec.2.1
lemma eU_spec (A : Matrix n n ℂ) (hA : Herm A) :
    A = eU A hA * diagonal (fun i => (eE A hA i : ℂ)) * (eU A hA)ᴴ :=
  (spectral A hA).choose_spec.choose_spec.2.2

open Classical in
/-- `f(A)` for Hermitian `A`; `0` if `A` is not Hermitian (never used in that case). -/
def fcal (A : Matrix n n ℂ) (f : ℝ → ℂ) : Matrix n n ℂ :=
  if hA : Herm A then eU A hA * diagonal (fun i => f (eE A hA i)) * (eU A hA)ᴴ else 0

lemma fcal_def {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) :
    fcal A f = eU A hA * diagonal (fun i => f (eE A hA i)) * (eU A hA)ᴴ := by
  simp [fcal, hA]

lemma fcal_mul {A : Matrix n n ℂ} (hA : Herm A) (f g : ℝ → ℂ) :
    fcal A f * fcal A g = fcal A (fun x => f x * g x) := by
  rw [fcal_def hA, fcal_def hA, fcal_def hA]
  calc _ = eU A hA * diagonal (fun i => f (eE A hA i)) * ((eU A hA)ᴴ * eU A hA)
            * diagonal (fun i => g (eE A hA i)) * (eU A hA)ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [eU_mul', mul_one, mul_assoc (eU A hA), diagonal_mul_diagonal]

lemma fcal_id {A : Matrix n n ℂ} (hA : Herm A) : fcal A (fun x => (x:ℂ)) = A := by
  rw [fcal_def hA, ← eU_spec A hA]

lemma fcal_one {A : Matrix n n ℂ} (hA : Herm A) : fcal A (fun _ => 1) = 1 := by
  rw [fcal_def hA]; simp [eU_mul]

lemma fcal_star {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) :
    (fcal A f)ᴴ = fcal A (fun x => star (f x)) := by
  rw [fcal_def hA, fcal_def hA]
  simp [conjTranspose_mul, mul_assoc, diagonal_conjTranspose]; rfl

lemma trace_fcal {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) :
    (fcal A f).trace = ∑ i, f (eE A hA i) := by
  rw [fcal_def hA, trace_mul_cycle, eU_mul', one_mul, trace_diagonal]

/-- What commutes with `A` commutes with `f(A)`. -/
lemma fcal_comm {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) {B : Matrix n n ℂ}
    (h : A * B = B * A) : fcal A f * B = B * fcal A f := by
  set U := eU A hA with hU
  set d := (fun i => (eE A hA i : ℂ))
  have key : diagonal d * (Uᴴ * B * U) = (Uᴴ * B * U) * diagonal d := by
    have h1 : Uᴴ * (A * B) * U = Uᴴ * (B * A) * U := by rw [h]
    rw [eU_spec A hA] at h1
    have l : Uᴴ * (U * diagonal d * Uᴴ * B) * U = diagonal d * (Uᴴ * B * U) := by
      calc _ = (Uᴴ * U) * diagonal d * (Uᴴ * B * U) := by simp only [mul_assoc]
        _ = _ := by rw [hU, eU_mul', one_mul]
    have r : Uᴴ * (B * (U * diagonal d * Uᴴ)) * U = (Uᴴ * B * U) * diagonal d := by
      calc _ = (Uᴴ * B * U) * diagonal d * (Uᴴ * U) := by simp only [mul_assoc]
        _ = _ := by rw [hU, eU_mul', mul_one]
    exact l.symm.trans (h1.trans r)
  have key2 : diagonal (fun i => f (eE A hA i)) * (Uᴴ * B * U)
      = (Uᴴ * B * U) * diagonal (fun i => f (eE A hA i)) := by
    ext i j
    have := congrFun (congrFun key i) j
    rw [diagonal_mul, mul_diagonal] at this ⊢
    by_cases hz : (Uᴴ * B * U) i j = 0
    · simp [hz]
    · have h2 : d i = d j := by
        have : (d i - d j) * (Uᴴ * B * U) i j = 0 := by rw [sub_mul, this]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hz
      have h3 : eE A hA i = eE A hA j := Complex.ofReal_injective h2
      rw [h3, mul_comm]
  rw [fcal_def hA]
  calc _ = U * (diagonal (fun i => f (eE A hA i)) * (Uᴴ * B * U)) * Uᴴ := by
            rw [show U * (diagonal (fun i => f (eE A hA i)) * (Uᴴ * B * U)) * Uᴴ
              = U * diagonal (fun i => f (eE A hA i)) * Uᴴ * B * (U * Uᴴ) by simp only [mul_assoc]]
            rw [hU, eU_mul, mul_one]
    _ = U * ((Uᴴ * B * U) * diagonal (fun i => f (eE A hA i))) * Uᴴ := by rw [key2]
    _ = (U * Uᴴ) * B * (U * diagonal (fun i => f (eE A hA i)) * Uᴴ) := by simp only [mul_assoc]
    _ = _ := by rw [hU, eU_mul, one_mul]

/-! ## Gibbs states -/
/-- `exp(-β H)` -/
def gexp (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ := fcal H (fun x => (Real.exp (-β * x) : ℂ))
/-- `Tr exp(-β H)` as a real number -/
def pf (β : ℝ) (H : Matrix n n ℂ) : ℝ := (gexp β H).trace.re
/-- `Tr ρ O`, `ρ = exp(-β H)/Z` -/
def gib (β : ℝ) (H O : Matrix n n ℂ) : ℂ := (gexp β H * O).trace / (pf β H : ℂ)
/-- lowest eigenvalue, as the infimum of the form on unit vectors -/
def gs (H : Matrix n n ℂ) : ℝ := sInf {r | ∃ v : Vec n, ‖v‖ = 1 ∧ r = (ev v H).re}

lemma pf_eq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) :
    pf β H = ∑ i, Real.exp (-β * eE H hH i) := by
  simp only [pf, gexp, trace_fcal hH, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma trace_gexp {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : (gexp β H).trace = (pf β H : ℂ) := by
  simp only [pf, gexp, trace_fcal hH, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma pf_pos [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : 0 < pf β H := by
  rw [pf_eq hH]; exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- the i-th chosen eigenvector -/
def eV (H : Matrix n n ℂ) (hH : Herm H) (i : n) : Vec n := WithLp.toLp 2 (fun j => eU H hH j i)

lemma eV_apply (H : Matrix n n ℂ) (hH : Herm H) (i j : n) : eV H hH i j = eU H hH j i := rfl

lemma eV_inner (H : Matrix n n ℂ) (hH : Herm H) (i j : n) :
    ⟪eV H hH i, eV H hH j⟫_ℂ = if i = j then 1 else 0 := by
  have := congrFun (congrFun (eU_mul' H hH) i) j
  simp only [mul_apply, conjTranspose_apply, one_apply] at this
  rw [← this, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [eV_apply, RCLike.inner_apply]; rw [mul_comm]; rfl

lemma eV_eig (H : Matrix n n ℂ) (hH : Herm H) (i : n) :
    act H (eV H hH i) = (eE H hH i : ℂ) • eV H hH i := by
  have h3 : H * eU H hH = eU H hH * diagonal (fun i => (eE H hH i : ℂ)) := by
    have := congrArg (· * eU H hH) (eU_spec H hH)
    simp only [mul_assoc, eU_mul', mul_one] at this
    exact this
  ext j
  have := congrFun (congrFun h3 j) i
  rw [mul_diagonal, mul_apply] at this
  rw [act_apply]; simp only [eV_apply, PiLp.smul_apply, smul_eq_mul]; rw [this, mul_comm]

/-- Expansion of the form of `H` in the eigenbasis. -/
lemma form_eq (H : Matrix n n ℂ) (hH : Herm H) (v : Vec n) :
    (ev v H).re = ∑ i, eE H hH i * ‖⟪eV H hH i, v⟫_ℂ‖^2 ∧ ‖v‖^2 = ∑ i, ‖⟪eV H hH i, v⟫_ℂ‖^2 := by
  set w : Vec n := act (eU H hH)ᴴ v with hw
  have hwi : ∀ i, w i = ⟪eV H hH i, v⟫_ℂ := by
    intro i; rw [hw, act_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_apply, eV_apply, RCLike.inner_apply]; rw [mul_comm]; rfl
  constructor
  · have h1 : ev v H = ⟪w, act (diagonal (fun i => (eE H hH i : ℂ))) w⟫_ℂ := by
      rw [ev]
      conv_lhs => rw [eU_spec H hH]
      rw [act_mul, act_mul, ← inner_act]
    rw [h1, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_apply]
    simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      RCLike.inner_apply, ← hwi]
    rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · have h2 : ‖v‖^2 = ‖w‖^2 := by
      have h3 : ⟪w, w⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [hw, inner_act, ← act_mul, eU_mul, act_one]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
      exact_mod_cast h3.symm
    rw [h2, EuclideanSpace.norm_sq_eq]; simp only [hwi]

/-- Lower bound of a Hermitian matrix by its trace of the exponential: the first step of Lemma I.4 and Cor. H.22(a). -/
theorem lower_of_pf {H : Matrix n n ℂ} (hH : Herm H) {β : ℝ} (hβ : 0 < β) (v : Vec n) :
    -(β⁻¹ * Real.log (pf β H)) * ‖v‖^2 ≤ (ev v H).re := by
  obtain ⟨h1, h2⟩ := form_eq H hH v
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h3 : Real.exp (-β * eE H hH i) ≤ pf β H := by
    rw [pf_eq hH]
    exact Finset.single_le_sum (f := fun i => Real.exp (-β * eE H hH i)) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have h4 : -β * eE H hH i ≤ Real.log (pf β H) := by
    have := Real.log_le_log (Real.exp_pos _) h3; rwa [Real.log_exp] at this
  have h5 : -(eE H hH i) ≤ β⁻¹ * Real.log (pf β H) := by
    rw [← sub_nonneg] at h4 ⊢
    have : β⁻¹ * Real.log (pf β H) - -eE H hH i = β⁻¹ * (Real.log (pf β H) - -β * eE H hH i) := by
      field_simp
    rw [this]; positivity
  linarith

/-- Trace of the exponential bounded by dimension and a lower bound of the form. -/
theorem pf_le_of_lower {H : Matrix n n ℂ} (hH : Herm H) {β m : ℝ} (hβ : 0 ≤ β)
    (h : ∀ v : Vec n, m * ‖v‖^2 ≤ (ev v H).re) : pf β H ≤ Fintype.card n * Real.exp (-β * m) := by
  rw [pf_eq hH, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
  have h1 := h (eV H hH i)
  have h2 : ‖eV H hH i‖^2 = 1 := by
    have := eV_inner H hH i i
    rw [inner_self_eq_norm_sq_to_K, if_pos rfl] at this
    apply Complex.ofReal_injective; push_cast; exact this
  have h3 : (ev (eV H hH i) H).re = eE H hH i := by
    rw [ev, eV_eig, inner_smul_right, eV_inner]; simp
  rw [h2, h3, mul_one] at h1
  nlinarith

end Mat
#print axioms spectral
#print axioms lower_of_pf
end FH.HI
