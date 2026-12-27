/-
FH.HR_Wedge (second encoding of Parts H, I): Lemma I.5 (line 1887), Steps 1-7, from the corrected Lemma I.1 (`I_1'`), Lemma I.3 and
Lemma I.4.  The named assumption `Wedge` of FH.I_Modes is proved here (`wedge_proof`), so `I_5` holds with no assumption beyond `I_1'`, `I_3`
and the inputs of Part H that stand in its statement.
-/
import FH.HR_Brk
import FH.HR_Char
import FH.I_Modes

open Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

/-! ## product vectors -/
section Ten
variable {C : Type*} [Fintype C] [DecidableEq C]
def ten (u v : Vec C) : Vec (C × C) := WithLp.toLp 2 fun s => u s.1 * v s.2
lemma ten_inner (u v u' v' : Vec C) : (inner ℂ (ten u v) (ten u' v') : ℂ) = inner ℂ u u' * inner ℂ v v' := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply]
  show (u' i * v' j) * conj (u i * v j) = _
  rw [map_mul]; ring
lemma kron_ten (A B : Matrix C C ℂ) (u v : Vec C) : act (A ⊗ₖ B) (ten u v) = ten (act A u) (act B v) := by
  ext s; rw [act_apply, Fintype.sum_prod_type]
  show _ = act A u s.1 * act B v s.2
  rw [act_apply, act_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    show (A s.1 i * B s.2 j) * (u i * v j) = _
    ring
lemma two_ten (K : Matrix C C ℂ) (u v : Vec C) : act (two K) (ten u v) = ten (act K u) v + ten u (act K v) := by
  unfold two l1 l2; rw [act_add, kron_ten, kron_ten, act_one, act_one]
/-- eigenvectors of a Hermitian `Q` with different eigenvalues are orthogonal, also for operators that commute with `Q` -/
lemma eig_orth {Q A : Matrix C C ℂ} (hQ : Herm Q) (hA : A * Q = Q * A) {u v : Vec C} {α β : ℝ} (hu : act Q u = (α:ℂ) • u) (hv : act Q v = (β:ℂ) • v)
    (h : α ≠ β) : (inner ℂ u (act A v) : ℂ) = 0 := by
  have h1 : (inner ℂ u (act (A * Q) v) : ℂ) = β * inner ℂ u (act A v) := by rw [act_mul, hv, act_vsmul, inner_smul_right]
  have h2 : (inner ℂ u (act (A * Q) v) : ℂ) = α * inner ℂ u (act A v) := by
    rw [hA, act_mul, ← inner_act, show Qᴴ = Q from hQ, hu, inner_smul_left, Complex.conj_ofReal]
  have h3 : ((α:ℂ) - β) * inner ℂ u (act A v) = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) h
  · exact h4
/-- same for a unitary -/
lemma unit_orth {T A : Matrix C C ℂ} (hT : Tᴴ * T = 1) (hA : T * A = A * T) {u v : Vec C} {z w : ℂ} (hu : act T u = z • u) (hv : act T v = w • v)
    (h : conj z * w ≠ 1) : (inner ℂ u (act A v) : ℂ) = 0 := by
  have h1 : (inner ℂ (act T u) (act T (act A v)) : ℂ) = inner ℂ u (act A v) := by rw [inner_act_left, ← act_mul, hT, act_one]
  have h2 : act T (act A v) = w • act A v := by rw [← act_mul, hA, act_mul, hv, act_vsmul]
  rw [h2, hu, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have h3 : (conj z * w - 1) * inner ℂ u (act A v) = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd (sub_eq_zero.mp h4) h
  · exact h4
end Ten

/-! ## one momentum vector -/
section Mom
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
lemma tt_impl (a : Site L) : Implements L (fun x => x + a) (TT a) := ⟨(TT_im a).u1, (TT_im a).c, TT_vac a⟩
include hD
lemma cj_bp (a p : Site L) : cj (TT a) (bp D.bF p) = chi p a • (bp D.bF p : FOp L) := by
  unfold bp; rw [cj_smul, cj_sum, smul_comm]; congr 1; rw [Finset.smul_sum, ← Equiv.sum_comp (shift a) fun x => chi p a • conj (chi p x) • (D.bF x : FOp L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cj_smul, cov_b hD (TT_im a), smul_smul]; congr 1
  show _ = chi p a * conj (chi p (x + a)); rw [chi_add, map_mul]
  calc _ = conj (chi p x) * (conj (chi p a) * chi p a) := by rw [chi_unit, mul_one]
    _ = _ := by ring
/-- all the scalar products of Steps 1 and 2 in one layer -/
structure Orth (K : FOp L) (χ : Vec (Fock L)) (u v : Site L → Vec (Fock L)) : Prop where
  uu : ∀ p q, p ≠ q → (inner ℂ (u p) (u q) : ℂ) = 0 ∧ (inner ℂ (u p) (act K (u q)) : ℂ) = 0
  vv : ∀ p q, p ≠ q → (inner ℂ (v p) (v q) : ℂ) = 0 ∧ (inner ℂ (v p) (act K (v q)) : ℂ) = 0
  uv : ∀ p q, (inner ℂ (u p) (v q) : ℂ) = 0 ∧ (inner ℂ (u p) (act K (v q)) : ℂ) = 0 ∧ (inner ℂ (v q) (u p) : ℂ) = 0 ∧ (inner ℂ (v q) (act K (u p)) : ℂ) = 0
  xu : ∀ p, (inner ℂ χ (u p) : ℂ) = 0 ∧ (inner ℂ χ (v p) : ℂ) = 0
  /-- no `b_q^{(†)}` leads from the span of `u, v` back to it -/
  back : ∀ p q k, (inner ℂ (u p) (act (bp D.bF q)ᴴ (u k)) : ℂ) = 0 ∧ (inner ℂ (u p) (act (bp D.bF q)ᴴ (v k)) : ℂ) = 0 ∧
    (inner ℂ (v p) (act (bp D.bF q)ᴴ (u k)) : ℂ) = 0 ∧ (inner ℂ (v p) (act (bp D.bF q)ᴴ (v k)) : ℂ) = 0
theorem orth_of {K : FOp L} (hKQ : K * Qop L = Qop L * K) (hKT : ∀ a, TT a * K = K * TT a) {χ : Vec (Fock L)}
    (hs : Sector L χ) (hm : IsMom L χ) : Orth (D := D) K χ (fun p => act (bp D.bF p)ᴴ χ) (fun p => act (bp D.bF p) χ) := by
  set q0 : ℝ := Nn L / 2 with hq0
  have hQχ : act (Qop L) χ = (q0:ℂ) • χ := Q_sec hs
  have hQ : Herm (Qop L) := Qop_herm L
  -- charges
  have up : ∀ (p : Site L) (w : Vec (Fock L)) (α : ℝ), act (Qop L) w = (α:ℂ) • w → act (Qop L) (act (bp D.bF p)ᴴ w) = ((α + 1 : ℝ):ℂ) • act (bp D.bF p)ᴴ w := by
    intro p w α h
    have e : Qop L * (bp D.bF p)ᴴ = (bp D.bF p)ᴴ * Qop L + (bp D.bF p : FOp L)ᴴ := by have := Qbp hD p; unfold brk at this; rw [sub_eq_iff_eq_add] at this; rw [this, add_comm]
    rw [← act_mul, e, act_add, act_mul, h, act_vsmul]; push_cast; rw [add_smul, one_smul]
  have dn : ∀ (p : Site L) (w : Vec (Fock L)) (α : ℝ), act (Qop L) w = (α:ℂ) • w → act (Qop L) (act (bp D.bF p) w) = ((α - 1 : ℝ):ℂ) • act (bp D.bF p) w := by
    intro p w α h
    have e : Qop L * bp D.bF p = bp D.bF p * Qop L - (bp D.bF p : FOp L) := by
      have := congrArg conjTranspose (Qbp hD (L := L) p); unfold brk at this
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, show (Qop L)ᴴ = Qop L from hQ] at this
      rw [sub_eq_iff_eq_add] at this; rw [this]; abel
    rw [← act_mul, e, act_sub, act_mul, h, act_vsmul]; push_cast; rw [sub_smul, one_smul]
  have one_Q : (1 : FOp L) * Qop L = Qop L * 1 := by simp
  have cu := fun p => up p χ q0 hQχ
  have cv := fun p => dn p χ q0 hQχ
  -- momenta
  choose z hz using fun a => hm.2 a (TT a) (tt_impl a)
  have hzz : ∀ a, conj (z a) * z a = 1 := by
    intro a
    have h1 : (inner ℂ (act (TT a) χ) (act (TT a) χ) : ℂ) = inner ℂ χ χ := by rw [inner_act_left, ← act_mul, (TT_im a).u2, act_one]
    rw [hz, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hm.1] at h1; simpa using h1
  have move : ∀ (a : Site L) (B : FOp L), act (TT a) (act B χ) = z a • act (cj (TT a) B) χ := by
    intro a B
    have : TT a * B = cj (TT a) B * TT a := by unfold cj; rw [mul_assoc, (TT_im a).u2, mul_one]
    rw [← act_mul, this, act_mul, hz, act_vsmul]
  have mv : ∀ a p, act (TT a) (act (bp D.bF p) χ) = (z a * chi p a) • act (bp D.bF p) χ := by
    intro a p; rw [move, cj_bp hD, act_smul, smul_smul]
  have mu : ∀ a p, act (TT a) (act (bp D.bF p)ᴴ χ) = (z a * conj (chi p a)) • act (bp D.bF p)ᴴ χ := by
    intro a p; rw [move, cj_star, cj_bp hD, conjTranspose_smul, act_smul, smul_smul]; rfl
  have sep : ∀ p q : Site L, p ≠ q → ∃ a, conj (chi p a) * chi q a ≠ 1 := by
    intro p q h; by_contra hc; push_neg at hc
    refine h (chi_sep fun a => ?_)
    calc chi p a = chi p a * (conj (chi p a) * chi q a) := by rw [hc, mul_one]
      _ = (conj (chi p a) * chi p a) * chi q a := by ring
      _ = _ := by rw [chi_unit, one_mul]
  have T1 : ∀ a, TT a * (1 : FOp L) = 1 * TT a := fun a => by rw [mul_one, one_mul]
  have OV : ∀ (A : FOp L), (∀ a, TT a * A = A * TT a) → ∀ p q, p ≠ q → (inner ℂ (act (bp D.bF p) χ) (act A (act (bp D.bF q) χ)) : ℂ) = 0 := by
    intro A hA p q h; obtain ⟨a, ha⟩ := sep p q h
    refine unit_orth (TT_im a).u2 (hA a) (mv a p) (mv a q) ?_
    rw [map_mul]; intro h1; apply ha; rw [← h1]
    calc _ = (conj (z a) * z a) * (conj (chi p a) * chi q a) := by rw [hzz, one_mul]
      _ = _ := by ring
  have OU : ∀ (A : FOp L), (∀ a, TT a * A = A * TT a) → ∀ p q, p ≠ q → (inner ℂ (act (bp D.bF p)ᴴ χ) (act A (act (bp D.bF q)ᴴ χ)) : ℂ) = 0 := by
    intro A hA p q h; obtain ⟨a, ha⟩ := sep q p (Ne.symm h)
    refine unit_orth (TT_im a).u2 (hA a) (mu a p) (mu a q) ?_
    rw [map_mul, Complex.conj_conj]; intro h1; apply ha; rw [← h1]
    calc _ = (conj (z a) * z a) * (conj (chi q a) * chi p a) := by rw [hzz, one_mul]
      _ = _ := by ring
  have aone : ∀ w : Vec (Fock L), w = act (1 : FOp L) w := fun w => (act_one w).symm
  constructor
  · intro p q h; exact ⟨by have := OU 1 T1 p q h; rwa [act_one] at this, OU K hKT p q h⟩
  · intro p q h; exact ⟨by have := OV 1 T1 p q h; rwa [act_one] at this, OV K hKT p q h⟩
  · intro p q
    refine ⟨?_, eig_orth hQ hKQ (cu p) (cv q) (by linarith), ?_, eig_orth hQ hKQ (cv q) (cu p) (by linarith)⟩
    · have := eig_orth hQ one_Q (cu p) (cv q) (by linarith); rwa [act_one] at this
    · have := eig_orth hQ one_Q (cv q) (cu p) (by linarith); rwa [act_one] at this
  · intro p
    constructor
    · have := eig_orth hQ one_Q hQχ (cu p) (by linarith); rwa [act_one] at this
    · have := eig_orth hQ one_Q hQχ (cv p) (by linarith); rwa [act_one] at this
  · intro p q k
    have a1 := up q _ _ (cu k); have a2 := up q _ _ (cv k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := eig_orth hQ one_Q (cu p) a1 (by linarith); rwa [act_one] at this
    · have := eig_orth hQ one_Q (cu p) a2 (by linarith); rwa [act_one] at this
    · have := eig_orth hQ one_Q (cv p) a1 (by linarith); rwa [act_one] at this
    · have := eig_orth hQ one_Q (cv p) a2 (by linarith); rwa [act_one] at this
end Mom

/-! ## the quadratic inequality -/
section Quad
variable {D : Local} {L : ℕ} [NeZero L]
/-- **Steps 1, 2 and 4**: expansion of (I5) on `χ⊗χ + x ∑_W σ_p T_p` -/
theorem quad_of {K : FOp L} (hK : Herm K) {χ : Vec (Fock L)} {e : ℝ} (hχ : ‖χ‖ = 1) (he : act K χ = (e:ℂ) • χ)
    {u v : Site L → Vec (Fock L)} (hu : u = fun p => act (bp D.bF p)ᴴ χ) (hv : v = fun p => act (bp D.bF p) χ)
    (O : Orth (D := D) K χ u v) (j : Bool) (h c : ℝ) (W : Finset (Site L)) (σ : Site L → ℝ) (hσ : ∀ p, σ p ^ 2 = 1)
    (H : ∀ w : Vec (Fock L × Fock L), -c * ‖w‖^2 ≤ (ev w (two K - (h:ℂ) • Jj D.bF j)).re) (x : ℝ) :
    0 ≤ (2 * e + c) - 2 * x * (h * ∑ p ∈ W, σ p * (-(2 * Nn L) * Real.sin (pj p j)) * (2 * (‖u p‖^2 * ‖v p‖^2)))
      + x^2 * (∑ p ∈ W, 2 * ((ev (u p) K).re * ‖v p‖^2 + ‖u p‖^2 * (ev (v p) K).re) + c * ∑ p ∈ W, 2 * (‖u p‖^2 * ‖v p‖^2)) := by
  let T : Site L → Vec (Fock L × Fock L) := fun p => ten (u p) (v p) + ten (v p) (u p)
  let Ψ := ten χ χ
  let w := ∑ p ∈ W, ((σ p : ℝ):ℂ) • T p
  have nsq : ∀ y : Vec (Fock L), (inner ℂ y y : ℂ) = ((‖y‖^2 : ℝ) : ℂ) := fun y => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have TT0 : ∀ p q, (inner ℂ (T p) (T q) : ℂ) = if p = q then ((2 * (‖u p‖^2 * ‖v p‖^2) : ℝ):ℂ) else 0 := by
    intro p q
    show (inner ℂ (ten (u p) (v p) + ten (v p) (u p)) (ten (u q) (v q) + ten (v q) (u q)) : ℂ) = _
    simp only [inner_add_left, inner_add_right, ten_inner, (O.uv p q).1, (O.uv q p).2.2.1, zero_mul, mul_zero, add_zero, zero_add]
    split_ifs with hpq
    · subst hpq; rw [nsq, nsq]; push_cast; ring
    · rw [(O.uu p q hpq).1, (O.vv p q hpq).1]; ring
  have TKT : ∀ p q, (inner ℂ (T p) (act (two K) (T q)) : ℂ) = if p = q then 2 * (ev (u p) K * ((‖v p‖^2 : ℝ):ℂ) + ((‖u p‖^2 : ℝ):ℂ) * ev (v p) K) else 0 := by
    intro p q
    show (inner ℂ (ten (u p) (v p) + ten (v p) (u p)) (act (two K) (ten (u q) (v q) + ten (v q) (u q))) : ℂ) = _
    rw [act_vadd, two_ten, two_ten]
    simp only [inner_add_left, inner_add_right, ten_inner, (O.uv p q).1, (O.uv p q).2.1, (O.uv q p).2.2.1, (O.uv q p).2.2.2, zero_mul, mul_zero, add_zero, zero_add]
    split_ifs with hpq
    · subst hpq; rw [nsq, nsq]; unfold ev; ring
    · rw [(O.uu p q hpq).1, (O.vv p q hpq).1, (O.uu p q hpq).2, (O.vv p q hpq).2]; ring
  have PT : ∀ p, (inner ℂ Ψ (T p) : ℂ) = 0 := by
    intro p; show (inner ℂ (ten χ χ) (ten (u p) (v p) + ten (v p) (u p)) : ℂ) = 0
    rw [inner_add_right, ten_inner, ten_inner, (O.xu p).1, (O.xu p).2]; ring
  have KP : act (two K) Ψ = ((2 * e : ℝ):ℂ) • Ψ := by
    show act (two K) (ten χ χ) = _
    rw [two_ten, he]
    ext s; show (e:ℂ) • χ s.1 * χ s.2 + χ s.1 * ((e:ℂ) • χ s.2) = ((2 * e : ℝ):ℂ) • (χ s.1 * χ s.2)
    simp only [smul_eq_mul]; push_cast; ring
  have JP' : act (Jj D.bF j) Ψ = ∑ q, ((-(2 * Nn L) * Real.sin (pj q j) : ℝ):ℂ) • T q := by
    rw [I6, act_smul, act_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [act_smul, smul_smul]
    have : act (TO D.bF q) Ψ = T q := by
      unfold TO; rw [act_add, kron_ten, kron_ten]; show _ = ten (u q) (v q) + ten (v q) (u q); rw [hu, hv]
    rw [this]; push_cast; rfl
  have TJT : ∀ p k, (inner ℂ (T p) (act (Jj D.bF j) (T k)) : ℂ) = 0 := by
    intro p k
    rw [I6, act_smul, act_sum, inner_smul_right, inner_sum, Finset.sum_eq_zero, mul_zero]
    intro q _
    rw [act_smul, inner_smul_right]
    have : (inner ℂ (T p) (act (TO D.bF q) (T k)) : ℂ) = 0 := by
      show (inner ℂ (ten (u p) (v p) + ten (v p) (u p)) (act (TO D.bF q) (ten (u k) (v k) + ten (v k) (u k))) : ℂ) = 0
      unfold TO; simp only [act_add, act_vadd, kron_ten]
      have b := O.back p q k
      simp only [inner_add_left, inner_add_right, ten_inner, b.1, b.2.1, b.2.2.1, b.2.2.2, zero_mul, mul_zero, add_zero]
    rw [this, mul_zero]
  have hKK : Herm (two K) := two_herm hK
  have hJ : Herm (Jj D.bF j : Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ) := Jj_herm _ j
  -- bilinear pieces with w
  have wT : ∀ q, (inner ℂ w (T q) : ℂ) = if q ∈ W then ((σ q * (2 * (‖u q‖^2 * ‖v q‖^2)) : ℝ):ℂ) else 0 := by
    intro q; show (inner ℂ (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) (T q) : ℂ) = _
    rw [sum_inner]
    simp only [inner_smul_left, TT0, Complex.conj_ofReal]
    split_ifs with hq
    · rw [Finset.sum_eq_single q]
      · rw [if_pos rfl]; push_cast; ring
      · intro p _ hp; rw [if_neg hp, mul_zero]
      · intro h; exact absurd hq h
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg (show ¬ p = q from fun e => hq (by rw [← e]; exact hp)), mul_zero]
  have ww : (inner ℂ w w : ℂ) = ((∑ p ∈ W, 2 * (‖u p‖^2 * ‖v p‖^2) : ℝ):ℂ) := by
    conv_lhs => rw [show w = ∑ p ∈ W, ((σ p : ℝ):ℂ) • T p from rfl]
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_smul_right]; have := wT p; rw [if_pos hp] at this
    rw [show (inner ℂ (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) (T p) : ℂ) = _ from this, ← Complex.ofReal_mul]; congr 1
    have := hσ p; linear_combination (2 * (‖u p‖^2 * ‖v p‖^2)) * this
  have wKw : (inner ℂ w (act (two K) w) : ℂ) = ∑ p ∈ W, 2 * (ev (u p) K * ((‖v p‖^2 : ℝ):ℂ) + ((‖u p‖^2 : ℝ):ℂ) * ev (v p) K) := by
    have e1 : act (two K) w = ∑ p ∈ W, ((σ p : ℝ):ℂ) • act (two K) (T p) := by
      show toEuclideanLin (two K) (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
    rw [e1, inner_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [inner_smul_right, show (inner ℂ w (act (two K) (T p)) : ℂ) = ∑ q ∈ W, ((σ q : ℝ):ℂ) * inner ℂ (T q) (act (two K) (T p)) by
      show (inner ℂ (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) _ : ℂ) = _
      rw [sum_inner]; exact Finset.sum_congr rfl fun q _ => by rw [inner_smul_left, Complex.conj_ofReal]]
    rw [Finset.sum_eq_single p]
    · rw [TKT, if_pos rfl, ← mul_assoc]
      have : ((σ p : ℝ):ℂ) * ((σ p : ℝ):ℂ) = 1 := by rw [← Complex.ofReal_mul, ← pow_two, hσ]; rfl
      rw [this, one_mul]
    · intro q _ hq; rw [TKT, if_neg hq, mul_zero]
    · intro h; exact absurd hp h
  have wJw : (inner ℂ w (act (Jj D.bF j) w) : ℂ) = 0 := by
    have e1 : act (Jj D.bF j) w = ∑ p ∈ W, ((σ p : ℝ):ℂ) • act (Jj D.bF j) (T p) := by
      show toEuclideanLin (Jj D.bF j) (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
    rw [e1, inner_sum]; refine Finset.sum_eq_zero fun p _ => ?_
    rw [inner_smul_right]
    have : (inner ℂ w (act (Jj D.bF j) (T p)) : ℂ) = 0 := by
      show (inner ℂ (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) _ : ℂ) = _
      rw [sum_inner]; exact Finset.sum_eq_zero fun q _ => by rw [inner_smul_left, TJT, mul_zero]
    rw [this, mul_zero]
  have wP : (inner ℂ Ψ w : ℂ) = 0 := by
    show (inner ℂ Ψ (∑ p ∈ W, ((σ p : ℝ):ℂ) • T p) : ℂ) = 0
    rw [inner_sum]; exact Finset.sum_eq_zero fun p _ => by rw [inner_smul_right, PT, mul_zero]
  have wP' : (inner ℂ w Ψ : ℂ) = 0 := by rw [← inner_conj_symm, wP, map_zero]
  have wJP : (inner ℂ w (act (Jj D.bF j) Ψ) : ℂ) = ((∑ p ∈ W, σ p * (-(2 * Nn L) * Real.sin (pj p j)) * (2 * (‖u p‖^2 * ‖v p‖^2)) : ℝ):ℂ) := by
    rw [JP', inner_sum, Complex.ofReal_sum, ← Finset.sum_subset (Finset.subset_univ W)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [inner_smul_right, wT, if_pos hp, ← Complex.ofReal_mul]; congr 1; ring
    · intro p _ hp; rw [inner_smul_right, wT, if_neg hp, mul_zero]
  have PJP : (inner ℂ Ψ (act (Jj D.bF j) Ψ) : ℂ) = 0 := by
    rw [JP', inner_sum]; exact Finset.sum_eq_zero fun p _ => by rw [inner_smul_right, PT, mul_zero]
  have PJw : (inner ℂ Ψ (act (Jj D.bF j) w) : ℂ) = conj (inner ℂ w (act (Jj D.bF j) Ψ) : ℂ) := by
    rw [inner_conj_symm, inner_act_left, show (Jj D.bF j)ᴴ = Jj D.bF j from hJ]
  have PP : (inner ℂ Ψ Ψ : ℂ) = 1 := by show (inner ℂ (ten χ χ) (ten χ χ) : ℂ) = 1; rw [ten_inner, nsq, hχ]; simp
  have PKw : (inner ℂ Ψ (act (two K) w) : ℂ) = 0 := by
    rw [← inner_act, show (two K)ᴴ = two K from hKK, KP, inner_smul_left, wP, mul_zero]
  have wKP : (inner ℂ w (act (two K) Ψ) : ℂ) = 0 := by rw [KP, inner_smul_right, wP', mul_zero]
  -- the test vector
  set R : ℝ := ∑ p ∈ W, σ p * (-(2 * Nn L) * Real.sin (pj p j)) * (2 * (‖u p‖^2 * ‖v p‖^2)) with hR
  set Wn : ℝ := ∑ p ∈ W, 2 * (‖u p‖^2 * ‖v p‖^2) with hWn
  have h1 := H (Ψ + (x:ℂ) • w)
  have n1 : ‖Ψ + (x:ℂ) • w‖^2 = 1 + x^2 * Wn := by
    have : ((‖Ψ + (x:ℂ) • w‖^2 : ℝ):ℂ) = ((1 + x^2 * Wn : ℝ):ℂ) := by
      have e0 : ((‖Ψ + (x:ℂ) • w‖^2 : ℝ):ℂ) = inner ℂ (Ψ + (x:ℂ) • w) (Ψ + (x:ℂ) • w) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [e0]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, wP, wP', PP, ww]
      push_cast; ring
    exact_mod_cast this
  have n2 : ev (Ψ + (x:ℂ) • w) (two K - (h:ℂ) • Jj D.bF j) =
      ((2 * e - 2 * x * (h * R) : ℝ):ℂ) + ((x^2 : ℝ):ℂ) * ∑ p ∈ W, 2 * (ev (u p) K * ((‖v p‖^2 : ℝ):ℂ) + ((‖u p‖^2 : ℝ):ℂ) * ev (v p) K) := by
    unfold ev at wKw ⊢
    rw [act_sub, act_smul]
    simp only [act_vadd, act_vsmul, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [wKw, wJw, PJP, PJw, wJP, PKw, wKP, KP, inner_smul_right, PP, Complex.conj_ofReal]
    push_cast; ring
  rw [n1, n2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h1
  have n3 : ∑ p ∈ W, (2 * (ev (u p) K * ((‖v p‖^2 : ℝ):ℂ) + ((‖u p‖^2 : ℝ):ℂ) * ev (v p) K)).re =
      ∑ p ∈ W, 2 * ((ev (u p) K).re * ‖v p‖^2 + ‖u p‖^2 * (ev (v p) K).re) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  rw [n3] at h1
  nlinarith [h1]
end Quad
#print axioms orth_of
#print axioms quad_of
end FH.HR
