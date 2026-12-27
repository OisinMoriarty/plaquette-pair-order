/-
FH.HX_TR: density and pair modes of the pure model: commutators, Parseval, the numbers `r_k`.
-/
import FH.HX_TQ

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
abbrev bq (q : HI.Site L) : SOp L := bp (bS L) q
lemma nx_bs (x : HI.Site L) : (nx x : SOp L) * (bS L x)ᴴ = (bS L x)ᴴ := by
  unfold nx bS; rw [emb_star, emb_mul, emb_mul]; congr 1
  ext a b; simp only [mul_apply, Fintype.sum_bool, conjTranspose_apply]; cases a <;> cases b <;> simp
lemma bs_nx (x : HI.Site L) : (bS L x)ᴴ * (nx x : SOp L) = 0 := by
  unfold nx bS; rw [emb_star, emb_mul, emb_mul, show ((fun a b : Bool => if a = false ∧ b = true then (1:ℂ) else 0 : Matrix Bool Bool ℂ)ᴴ * _ : Matrix Bool Bool ℂ) = 0 from ?_]
  · ext s t; rw [emb_ap]; simp
  · ext a b; simp only [mul_apply, Fintype.sum_bool, conjTranspose_apply]; cases a <;> cases b <;> simp
lemma nx_c {x z : HI.Site L} (h : x ≠ z) : (nx x : SOp L) * (bS L z)ᴴ = (bS L z)ᴴ * nx x := (nx_lo x).comm (bS_lo (Finset.mem_singleton_self z)).star (by simpa using fun e => h e.symm)
lemma nx_br (x z : HI.Site L) : brk (nx x : SOp L) (bS L z)ᴴ = if x = z then (bS L z)ᴴ else 0 := by
  unfold brk; split_ifs with h
  · subst h; rw [nx_bs, bs_nx, sub_zero]
  · rw [nx_c h, sub_self]
lemma nx_h (x : HI.Site L) : (nx x : SOp L)ᴴ = nx x := by unfold nx; rw [conjTranspose_mul, conjTranspose_conjTranspose]
lemma bqs (q : HI.Site L) : (bq q)ᴴ = ((Nn L)⁻¹ : ℂ) • ∑ z, chi q z • (bS L z)ᴴ := by
  unfold bq bp; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, Complex.star_def, Complex.conj_conj]
lemma nqs (k : HI.Site L) : (nq k : SOp L)ᴴ = nq (-k) := by
  unfold nq; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, nx_h, Complex.star_def, chi_negl]
lemma brk_suml' {ι : Type*} (s : Finset ι) (A : ι → SOp L) (B : SOp L) : brk (∑ i ∈ s, A i) B = ∑ i ∈ s, brk (A i) B := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
lemma brk_sumr' {ι : Type*} (s : Finset ι) (A : ι → SOp L) (B : SOp L) : brk B (∑ i ∈ s, A i) = ∑ i ∈ s, brk B (A i) := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
lemma brk_sml (z : ℂ) (A B : SOp L) : brk (z • A) B = z • brk A B := by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
/-- `[n_k, b_q†] = b_{q-k}†/N` -/
lemma nq_bs (k q : HI.Site L) : brk (nq k : SOp L) (bq q)ᴴ = ((Nn L)⁻¹ : ℂ) • (bq (q - k))ᴴ := by
  rw [bqs, bqs, brk_smul']; congr 1; unfold nq; rw [brk_sml, brk_suml']
  have : ∀ x, brk (conj (chi k x) • (nx x : SOp L)) (∑ z, chi q z • (bS L z)ᴴ) = chi (q - k) x • (bS L x)ᴴ := fun x => by
    rw [brk_sml, brk_sumr', Finset.sum_eq_single x]
    · rw [brk_smul', nx_br, if_pos rfl, smul_smul, sub_eq_add_neg, chi_add', chi_negl, mul_comm]
    · intro z _ hz; rw [brk_smul', nx_br, if_neg (Ne.symm hz), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [this]
lemma nq_b (k q : HI.Site L) : brk (nq k : SOp L) (bq q) = (-((Nn L)⁻¹ : ℂ)) • bq (q + k) := by
  have h := congrArg conjTranspose (nq_bs (-k) q)
  rw [brk_star, conjTranspose_conjTranspose, nqs, neg_neg, conjTranspose_smul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def, Complex.conj_ofReal, sub_neg_eq_add] at h
  rw [neg_smul, ← h]; unfold brk; abel
lemma nq_comm (k k' : HI.Site L) : (nq k : SOp L) * nq k' = nq k' * nq k := by
  have : ∀ x y : HI.Site L, (nx x : SOp L) * nx y = nx y * nx x := fun x y => by
    by_cases h : x = y
    · rw [h]
    · exact (nx_lo x).comm (nx_lo y) (by simpa using fun e => h e.symm)
  have c : ∀ x y : HI.Site L, Commute (nx x : SOp L) (nx y) := this
  have : Commute (nq k : SOp L) (nq k') := by
    unfold nq; exact ((Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ((c x y).smul_left _).smul_right _).smul_left _).smul_right _
  exact this
lemma nq_inv (z : HI.Site L) : (nx z : SOp L) = ∑ k, chi k z • nq k := bp_inv (b := (nx : HI.Site L → SOp L)) z

/-! ## Parseval -/
lemma pars_op (Z : HI.Site L → SOp L) : ∑ z, (∑ q, chi q z • Z q)ᴴ * (∑ q, chi q z • Z q) = (Nn L : ℂ) • ∑ q, (Z q)ᴴ * Z q := by
  have : ∀ z, (∑ q, chi q z • Z q)ᴴ * (∑ q, chi q z • Z q) = ∑ q, ∑ q', chi (q' - q) z • ((Z q)ᴴ * Z q') := fun z => by
    rw [conjTranspose_sum, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, sub_eq_add_neg, chi_add', chi_negl, mul_comm]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · rw [← Finset.sum_smul, chi_sum_x, if_pos (sub_self q)]
  · intro q' _ h; rw [← Finset.sum_smul, chi_sum_x, if_neg (sub_ne_zero.mpr h), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
variable {ρ : SOp L}
lemma pars_a (st : IsState ρ) (Z : HI.Site L → SOp L) : ∑ z, sn ρ (∑ q, chi q z • Z q) ^ 2 = Nn L * ∑ q, sn ρ (Z q) ^ 2 := by
  simp only [sn_sq st]; rw [← Complex.re_sum, ← ex_sum', pars_op, ex_smul', Complex.re_ofReal_mul, ex_sum', Complex.re_sum]
lemma pars_b (st : IsState ρ) (X : HI.Site L → SOp L) : ∑ k, sn ρ (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • X x) ^ 2 = (Nn L)⁻¹ * ∑ x, sn ρ (X x) ^ 2 := by
  have N0 := Nn_pos (L := L)
  have h := pars_a st X
  have e : ∀ k, sn ρ (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • X x) ^ 2 = ((Nn L)⁻¹)^2 * sn ρ (∑ x, chi x (-k) • X x) ^ 2 := fun k => by
    rw [sn_smul st, mul_pow, nNi]; congr 4; funext x; rw [chi_symm x (-k), chi_negl]
  simp only [e]; rw [← Finset.mul_sum, show ∑ k : HI.Site L, sn ρ (∑ x, chi x (-k) • X x) ^ 2 = _ from Equiv.sum_comp (Equiv.neg (HI.Site L)) fun k => sn ρ (∑ x, chi x k • X x) ^ 2, h]
  field_simp

/-! ## centred densities -/
def nuR (ρ : SOp L) : ℝ := (ex ρ (nq 0)).re
/-- `n_k - δ_{k0} ν` -/
def nt (ν : ℝ) (k : HI.Site L) : SOp L := nq k - (if k = 0 then (ν:ℂ) else 0) • 1
lemma nt_ne {ν : ℝ} {k : HI.Site L} (h : k ≠ 0) : nt ν k = nq k := by unfold nt; rw [if_neg h, zero_smul, sub_zero]
lemma nt_four (ν : ℝ) (k : HI.Site L) : nt ν k = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • (nx x - (ν:ℂ) • 1) := by
  unfold nt nq; simp only [smul_sub]; rw [Finset.sum_sub_distrib, smul_sub]; congr 1
  simp only [smul_smul]; rw [← Finset.sum_smul, ← Finset.sum_mul, smul_smul, ← map_sum, chi_sum_x]; congr 1
  split_ifs
  · rw [Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ NnC, one_mul]
  · simp
lemma nt_inv (ν : ℝ) (z : HI.Site L) : (nx z : SOp L) - (ν:ℂ) • 1 = ∑ k, chi k z • nt ν k := by
  unfold nt; simp only [smul_sub]; rw [Finset.sum_sub_distrib, ← nq_inv]; congr 1
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, chi_symm, chi_zero, one_smul]
  · intro k _ h; rw [if_neg h, zero_smul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma nts (ν : ℝ) (k : HI.Site L) : (nt ν k)ᴴ = nt ν (-k) := by
  unfold nt; rw [conjTranspose_sub, nqs, conjTranspose_smul, conjTranspose_one]; congr 2
  by_cases h : k = 0
  · rw [if_pos h, if_pos (by rw [h, neg_zero]), Complex.star_def, Complex.conj_ofReal]
  · rw [if_neg h, if_neg (neg_ne_zero.mpr h), star_zero]
lemma brk_1l (z : ℂ) (A B : SOp L) : brk (A - z • 1) B = brk A B := by unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
lemma nt_bs (ν : ℝ) (k q : HI.Site L) : brk (nt ν k) (bq q)ᴴ = ((Nn L)⁻¹ : ℂ) • (bq (q - k))ᴴ := by unfold nt; rw [brk_1l, nq_bs]
lemma nt_b (ν : ℝ) (k q : HI.Site L) : brk (nt ν k) (bq q) = (-((Nn L)⁻¹ : ℂ)) • bq (q + k) := by unfold nt; rw [brk_1l, nq_b]
lemma nt_comm (ν : ℝ) (k k' : HI.Site L) : nt ν k * nt ν k' = nt ν k' * nt ν k := by
  have h : Commute (nq k : SOp L) (nq k') := nq_comm k k'
  have : Commute (nt ν k) (nt ν k') := by
    unfold nt; exact (h.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))
  exact this
lemma nt_mom (ν : ℝ) (k : HI.Site L) : Mom k (nt ν k) := by
  by_cases h : k = 0
  · subst h; unfold nt; exact (nq_mom 0).sub (one_mom.smul _)
  · rw [nt_ne h]; exact nq_mom k
lemma nt_chg (ν : ℝ) (k : HI.Site L) : Chg 0 (nt ν k) := by unfold nt; exact (nq_chg k).sub (one_chg.smul _)
lemma sn_nts (st : IsState ρ) (ν : ℝ) (k : HI.Site L) : sn ρ (nt ν (-k)) = sn ρ (nt ν k) := by
  unfold sn; rw [nts, nts, neg_neg, nt_comm]
lemma nc_le {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (x : HI.Site L) : opN ((nx x : SOp L) - (ν:ℂ) • 1) ≤ 2 := by
  rw [sub_eq_add_neg, ← neg_smul]
  have a := nx_le x
  have b : opN ((-(ν:ℂ)) • (1 : SOp L)) ≤ 1 := by
    refine (opN_smul' _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0]; exact mul_le_one₀ h1 (opN_nonneg _) (opN_iso (by rw [conjTranspose_one, one_mul]))
  exact (opN_add _ _).trans (by linarith)
/-- total mass of the modes -/
lemma r_tot (st : IsState ρ) {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : ∑ k, sn ρ (nt ν k) ^ 2 ≤ 4 := by
  have N0 := Nn_pos (L := L)
  simp only [nt_four]; rw [pars_b st fun x => nx x - (ν:ℂ) • 1, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun _ => (4:ℝ)) fun x _ => ?_).trans (le_of_eq ?_)
  · have := (sn_le st _).trans (nc_le h0 h1 x); have := pow_le_pow_left₀ (sn_nn _) this 2; linarith
  · rw [Finset.sum_const, nsmul_eq_mul, card_N]
lemma b_tot (st : IsState ρ) : ∑ k, sn ρ (bq k) ^ 2 ≤ 1 := by
  have N0 := Nn_pos (L := L)
  have := pars_b st (bS L); rw [show ∑ k, sn ρ (bq k) ^ 2 = _ from this, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans (le_of_eq ?_)
  · exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (bS_le x))
  · rw [Finset.sum_const, nsmul_eq_mul, card_N]
end S
end FH.HX.Pm
