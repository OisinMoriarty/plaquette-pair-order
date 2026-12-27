/-
FH.HX_TX: one nonzero mode of Theorem H.16 for the pure model, (H41) and the estimate before (H42): `one_mode`.
-/
import FH.HX_TW

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section gen
variable {m : Type} [Fintype m] [DecidableEq m]
lemma dc_alg (B b n n' H : Matrix m m ℂ) (cn : n * n' = n' * n) : brk (B * n') (brk H (n * b)) =
    -(brk B (brk n H) * (n' * b) + B * brk n' (brk n H) * b + brk n H * (B * brk n' b) + brk n H * (brk B b * n')) +
      (brk B n * brk H b * n' + brk B n * brk n' (brk H b) + n * brk B (brk H b) * n' + n * (B * brk n' (brk H b)) * 1) := by
  have s : ∀ X Y : Matrix m m ℂ, X * n * n' * Y = X * n' * n * Y := fun X Y => by rw [mul_assoc X n n', cn, ← mul_assoc]
  have k1 := s B (H * b); have k2 := s B (b * H)
  have z : brk (B * n') (brk H (n * b)) - (-(brk B (brk n H) * (n' * b) + B * brk n' (brk n H) * b + brk n H * (B * brk n' b) + brk n H * (brk B b * n')) +
      (brk B n * brk H b * n' + brk B n * brk n' (brk H b) + n * brk B (brk H b) * n' + n * (B * brk n' (brk H b)) * 1)) =
      -(B * n * n' * (H * b) - B * n' * n * (H * b)) + (B * n * n' * (b * H) - B * n' * n * (b * H)) := by unfold brk; noncomm_ring
  rw [k1, k2, sub_self, sub_self, neg_zero, add_zero] at z; exact sub_eq_zero.mp z
lemma dc_num {N u r a b c d e : ℝ} (hN : 0 < N) (h1 : a ≤ 48 * u / N) (h2 : b ≤ 2 / N * 48 * r) (h3 : c ≤ 2 / N * (48 / N)) (h4 : d ≤ 48 / N * r) (h5 : e ≤ 1 * (48 / N) * r) :
    a + (b + c + d + e) ≤ (48 * u + 192 * r + 96 / N) / N := by
  have : (48 * u + 192 * r + 96 / N) / N = 48 * u / N + (2 / N * 48 * r + 2 / N * (48 / N) + 48 / N * r + 1 * (48 / N) * r) := by ring
  rw [this]; linarith
lemma dc_bd {ρ B b n R C : Matrix m m ℂ} (st : IsState ρ) {u N : ℝ} (P0 : 0 ≤ u) (N0 : 0 < N) (B1 : opN B ≤ 1) (b1 : opN b ≤ 1) (n1 : opN nᴴ ≤ 1) (r1 : sn ρ n ≤ 1) (rs : sn ρ nᴴ = sn ρ n)
    (R0 : opN R ≤ 8 * u) (R1 : opN (brk B R) ≤ 8 * u * N⁻¹) (R2 : opN (brk nᴴ R) ≤ 8 * u * N⁻¹) (c1 : opN (brk nᴴ b) ≤ 2 / N) (c2 : opN (brk B b) ≤ 2 / N) (c3 : opN (brk B n) ≤ 2 / N)
    (C0 : opN C ≤ 48) (C1 : opN (brk B C) ≤ 48 / N) (C2 : opN (brk nᴴ C) ≤ 48 / N) :
    ‖ex ρ (-(brk B R * (nᴴ * b) + B * brk nᴴ R * b + R * (B * brk nᴴ b) + R * (brk B b * nᴴ)) +
      (brk B n * C * nᴴ + brk B n * brk nᴴ C + n * brk B C * nᴴ + n * (B * brk nᴴ C) * 1))‖ ≤ (48 * u + 192 * sn ρ n + 96 / N) / N := by
  have r0 := sn_nn (ρ := ρ) n
  have t1 : opN (brk B R * (nᴴ * b)) ≤ 8 * u * N⁻¹ * (1 * 1) := mul3 R1 (mul3 n1 b1)
  have t2 : opN (B * brk nᴴ R * b) ≤ 1 * (8 * u * N⁻¹) * 1 := mul3 (mul3 B1 R2) b1
  have t3 : opN (R * (B * brk nᴴ b)) ≤ 8 * u * (1 * (2 / N)) := mul3 R0 (mul3 B1 c1)
  have t4 : opN (R * (brk B b * nᴴ)) ≤ 8 * u * (2 / N * 1) := mul3 R0 (mul3 c2 n1)
  have u1 : ‖ex ρ (brk B n * C * nᴴ)‖ ≤ 2 / N * 48 * sn ρ n := by
    have := sn_cs3 st 1 (brk B n * C) nᴴ; rw [conjTranspose_one, one_mul, sn_one st, one_mul, rs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul3 c3 C0) r0)
  have u2 : ‖ex ρ (brk B n * brk nᴴ C)‖ ≤ 2 / N * (48 / N) := (ex_le st _).trans (mul3 c3 C2)
  have u3 : ‖ex ρ (n * brk B C * nᴴ)‖ ≤ 48 / N * sn ρ n := by
    have := sn_cs3 st nᴴ (brk B C) nᴴ; rw [rs, conjTranspose_conjTranspose] at this
    refine this.trans (mul_le_mul C1 (mul_le_of_le_one_left r0 r1) (by positivity) (by positivity))
  have u4 : ‖ex ρ (n * (B * brk nᴴ C) * 1)‖ ≤ 1 * (48 / N) * sn ρ n := by
    have := sn_cs3 st nᴴ (B * brk nᴴ C) 1; rw [rs, sn_one st, mul_one (sn ρ n), conjTranspose_conjTranspose] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul3 B1 C2) r0)
  have v : ‖ex ρ (-(brk B R * (nᴴ * b) + B * brk nᴴ R * b + R * (B * brk nᴴ b) + R * (brk B b * nᴴ)))‖ ≤ 48 * u / N := by
    have ng : ∀ X : Matrix m m ℂ, ex ρ (-X) = -ex ρ X := fun X => by have := ex_smul' ρ (-1) X; simpa using this
    rw [ng, norm_neg]; refine (ex_le st _).trans ?_
    have w1 := opN_add (brk B R * (nᴴ * b) + B * brk nᴴ R * b + R * (B * brk nᴴ b)) (R * (brk B b * nᴴ))
    have w2 := opN_add (brk B R * (nᴴ * b) + B * brk nᴴ R * b) (R * (B * brk nᴴ b))
    have w3 := opN_add (brk B R * (nᴴ * b)) (B * brk nᴴ R * b)
    have : 48 * u / N = 8 * u * N⁻¹ * (1 * 1) + 1 * (8 * u * N⁻¹) * 1 + 8 * u * (1 * (2 / N)) + 8 * u * (2 / N * 1) := by ring
    linarith
  rw [ex_add', ex_add' _ (_ + _ + _), ex_add' _ (_ + _), ex_add' _ (brk B n * C * nᴴ)]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))).trans (dc_num N0 v u1 u2 u3 u4))
end gen

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
lemma exp1 (θ : ℝ) : ‖1 - Complex.exp (Complex.I * (θ:ℂ))‖ ≤ |θ| := by
  have h : ‖1 - Complex.exp (Complex.I * (θ:ℂ))‖^2 ≤ θ^2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im]
    have a : 1 - θ^2/2 ≤ Real.cos θ := by
      have h1 := sin_sq_le (θ/2); have h2 := Real.cos_two_mul (θ/2); have h3 := Real.sin_sq_add_cos_sq (θ/2)
      rw [show 2 * (θ/2) = θ by ring] at h2; rw [h2]; nlinarith
    have b := Real.sin_sq_add_cos_sq θ; nlinarith
  exact abs_le_of_sq_le_sq' (by rwa [sq_abs]) (abs_nonneg _) |>.2
lemma chi_e1 (q : HI.Site L) (j : Bool) : Complex.exp (Complex.I * (pj q j : ℂ)) = chi q (e1 L j) := by
  rw [chi_om, dt_e1]; unfold pj
  have h2 := exp_mom (L := L) (co q j) 1
  by_cases h1 : L = 1
  · subst h1
    have a : co q j = 0 := Subsingleton.elim _ _
    rw [a, om_zero]; unfold mom rep; simp
  · haveI : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
    rw [ZMod.val_one, Nat.cast_one, mul_one, mul_one] at h2; exact h2
lemma pj_le (q : HI.Site L) (j : Bool) : |pj q j| ≤ pinf q := by unfold pinf; cases j; exacts [le_max_left _ _, le_max_right _ _]
/-- gradient of a character on an edge -/
lemma chi_grad (p : HI.Site L) (e : Link L) : ‖conj (chi p e.fst) - conj (chi p e.snd)‖ ≤ pinf p := by
  rw [← map_sub, RCLike.norm_conj]
  have : chi p e.fst - chi p e.snd = chi p e.1 * (1 - chi p (e1 L e.2)) := by unfold Link.fst Link.snd; rw [chi_add]; ring
  rw [this, norm_mul, chi_n1, one_mul, ← chi_e1]; exact (exp1 _).trans (pj_le p e.2)
lemma nq_bS (p z : HI.Site L) : brk (nq p : SOp L) (bS L z) = (-(((Nn L)⁻¹ : ℂ) * conj (chi p z))) • bS L z := by
  unfold nq; rw [brk_sml, brk_suml', Finset.sum_eq_single z]
  · have := nx_brb (L := L) z z 0; rw [zero_smul, sub_zero, if_pos rfl] at this; rw [brk_sml, this]; module
  · intro x _ hx; have := nx_brb (L := L) x z 0; rw [zero_smul, sub_zero, if_neg hx] at this; rw [brk_sml, this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma nq_bSs (p z : HI.Site L) : brk (nq p : SOp L) (bS L z)ᴴ = (((Nn L)⁻¹ : ℂ) * conj (chi p z)) • (bS L z)ᴴ := by
  unfold nq; rw [brk_sml, brk_suml', Finset.sum_eq_single z]
  · rw [brk_sml, nx_br, if_pos rfl]; module
  · intro x _ hx; rw [brk_sml, nx_br, if_neg hx, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- the hop on an edge -/
def Te (e : Link L) : SOp L := (bS L e.fst)ᴴ * bS L e.snd
lemma nq_Te (p : HI.Site L) (e : Link L) : brk (nq p : SOp L) (Te e) = (((Nn L)⁻¹ : ℂ) * (conj (chi p e.fst) - conj (chi p e.snd))) • Te e := by
  unfold Te; rw [brk_mul', nq_bSs, nq_bS]; simp only [smul_mul_assoc, mul_smul_comm]; module
lemma nq_Te' (p : HI.Site L) (e : Link L) : brk (nq p : SOp L) (Te e)ᴴ = (-(((Nn L)⁻¹ : ℂ) * (conj (chi p e.fst) - conj (chi p e.snd)))) • (Te e)ᴴ := by
  unfold Te; rw [conjTranspose_mul, conjTranspose_conjTranspose, brk_mul', nq_bSs, nq_bS]; simp only [smul_mul_assoc, mul_smul_comm]; module
lemma HX_Te : HX L = -((1/2:ℂ) • ∑ e : Link L, (Te e + (Te e)ᴴ)) := by
  unfold HX Exch Te; congr 2; exact Finset.sum_congr rfl fun e _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
/-- `[n_p, H]` -/
lemma Rp_eq (μ : ℝ) (p : HI.Site L) : brk (nq p : SOp L) (Hm L μ) = ∑ e : Link L, ((-(1/2:ℂ)) * (((Nn L)⁻¹ : ℂ) * (conj (chi p e.fst) - conj (chi p e.snd)))) • (Te e - (Te e)ᴴ) := by
  have a : brk (nq p : SOp L) (nS L) = 0 := by unfold brk; rw [chg0.mp (nq_chg p), sub_self]
  have b : brk (nq p : SOp L) (Hm L μ) = brk (nq p) (HX L) - (μ:ℂ) • brk (nq p) (nS L) := by unfold Hm brk; rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
  rw [b, a, smul_zero, sub_zero, HX_Te, ← neg_smul, brk_smul', brk_sumr', Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [brk_add', nq_Te, nq_Te']; module
lemma Rp_Q (μ : ℝ) (p : HI.Site L) : Q (NP L) (Nn L)⁻¹ 1 (8 * pinf p) (brk (nq p) (Hm L μ)) := by
  have N0 := Nn_pos (L := L)
  rw [Rp_eq]
  have b : ∀ e : Link L, Q (NP L) (Nn L)⁻¹ 1 8 (Te e - (Te e)ᴴ) := fun e => by
    have l1 : Lo (Link.set e) (Te e) := (bS_lo (by unfold Link.set; simp)).star.mul (bS_lo (by unfold Link.set; simp))
    have o1 : opN (Te e) ≤ 1 := (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bS_le _)) (opN_nonneg _) (bS_le _))
    have o2 : opN (Te e - (Te e)ᴴ) ≤ 2 := by
      have k1 := opN_add (Te e) ((-1:ℂ) • (Te e)ᴴ); have k2 := opN_smul' (-1:ℂ) (Te e)ᴴ; have k3 := opN_star_le (Te e)
      rw [norm_neg, norm_one, one_mul] at k2; rw [neg_one_smul, ← sub_eq_add_neg] at k1; rw [neg_one_smul] at k2; linarith
    refine (blockP 1 (l1.sub l1.star) ⟨e.fst, by unfold Link.set; simp⟩).mono kNn ?_
    have h1 : ((Link.set e).card : ℝ) ≤ 2 := by exact_mod_cast set_card e
    rw [pow_one]; have := mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) o2 (opN_nonneg _) (by norm_num); linarith
  refine (Q.sum Finset.univ fun e _ => (b e).smul _).mono kNn ?_
  refine (Finset.sum_le_sum (g := fun _ => (1/2) * (Nn L)⁻¹ * pinf p * 8) fun e _ => ?_).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, nNi, norm_neg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    have := mul_le_mul_of_nonneg_left (chi_grad p e) (show 0 ≤ 1/2 * (Nn L)⁻¹ * 8 by positivity); linarith
  · rw [Finset.sum_const, nsmul_eq_mul, cardLk]; field_simp
lemma brNP {A B : SOp L} (hA : A ∈ NP L) (hB : B ∈ NP L) : opN (brk A B) ≤ 2 / Nn L := by
  have N0 := Nn_pos (L := L)
  obtain ⟨M, hM, e⟩ := instP.br _ hA _ hB
  rw [e]; refine (opN_smul' _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (instP.le _ hM)).trans (le_of_eq (by ring))
/-- `A_p = n_p B†` -/
def Ap (p : HI.Site L) : SOp L := nq p * (bq 0)ᴴ
lemma sn_nqs {ρ : SOp L} (p : HI.Site L) : sn ρ (nq p)ᴴ = sn ρ (nq p) := by unfold sn; rw [conjTranspose_conjTranspose, nqs, nq_comm]
/-- double commutator of `A_p` -/
lemma dc_Ap (hμ : |μ| ≤ 1) {ρ : SOp L} (st : IsState ρ) (p : HI.Site L) :
    ‖ex ρ (brk (Ap p)ᴴ (brk (Hm L μ) (Ap p)))‖ ≤ (48 * pinf p + 192 * sn ρ (nq p) + 96 / Nn L) / Nn L := by
  have nP' : (nq p : SOp L)ᴴ ∈ NP L := by rw [nqs]; exact nq_NP _
  have h0 : (Ap p : SOp L)ᴴ = bq 0 * (nq p)ᴴ := by unfold Ap; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h0]; unfold Ap; rw [dc_alg _ _ _ _ _ (by rw [nqs]; exact nq_comm _ _)]
  exact dc_bd st (pinf0 p) (Nn_pos (L := L)) (instP.le _ (bp_NP 0)) (instP.le _ (bps_NP 0)) (instP.le _ nP') ((sn_le st _).trans (instP.le _ (nq_NP p))) (sn_nqs p)
    (Rp_Q μ p).op ((Rp_Q μ p).2 _ (bp_NP 0)) ((Rp_Q μ p).2 _ nP') (brNP nP' (bps_NP 0)) (brNP (bp_NP 0) (bps_NP 0)) (brNP (bp_NP 0) (nq_NP p))
    (dc_le hμ (bp_NP 0) (bps_NP 0)).1 (dc_le hμ (bp_NP 0) (bps_NP 0)).2 (dc_le hμ nP' (bps_NP 0)).2
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.dc_Ap
