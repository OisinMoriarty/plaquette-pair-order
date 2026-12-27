/-
FH.HX_XN: density and pair modes for an abstract system (`SysN`): commutators, Parseval, the numbers `r_k`; port of FH.HX_TR.
-/
import FH.HX_XG

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3)

/-- `Sys` with local densities `n_x`: `[n_x, b_z†] = δ_{xz} b_x†`, `n_x b_x† = b_x†`, `b_x† n_x = 0` (true on failures, where `b_x†` vanishes) -/
class SysN (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] extends Sys L n where
  nx : HI.Site L → Matrix n n ℂ
  nx_h : ∀ x, (nx x)ᴴ = nx x
  nx_cc : ∀ x y, nx x * nx y = nx y * nx x
  nx_le : ∀ x, opN (nx x) ≤ 3
  nx_bs : ∀ x, nx x * (b x)ᴴ = (b x)ᴴ
  bs_nx : ∀ x, (b x)ᴴ * nx x = 0
  nx_c : ∀ x z, x ≠ z → nx x * (b z)ᴴ = (b z)ᴴ * nx x
  nx_U : ∀ a x, U a * nx x * (U a)ᴴ = nx (x - a)
  nx_N : N = ∑ x, nx x
section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
abbrev nx (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (x : HI.Site L) : Matrix n n ℂ := SysN.nx x
abbrev bq (n : Type) [Fintype n] [DecidableEq n] [Sys L n] (q : HI.Site L) : Matrix n n ℂ := bp (bs L n) q
def nq (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (q : HI.Site L) : Matrix n n ℂ := ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi q x) • nx n x
lemma nx_h (x : HI.Site L) : (nx n x : Matrix n n ℂ)ᴴ = nx n x := SysN.nx_h x
lemma nx_le (x : HI.Site L) : opN (nx n x : Matrix n n ℂ) ≤ 3 := SysN.nx_le x
lemma nx_bs (x : HI.Site L) : (nx n x : Matrix n n ℂ) * (bs L n x)ᴴ = (bs L n x)ᴴ := SysN.nx_bs x
lemma bs_nx (x : HI.Site L) : (bs L n x)ᴴ * (nx n x : Matrix n n ℂ) = 0 := SysN.bs_nx x
lemma nx_c {x z : HI.Site L} (h : x ≠ z) : (nx n x : Matrix n n ℂ) * (bs L n z)ᴴ = (bs L n z)ᴴ * nx n x := SysN.nx_c x z h
lemma nq_mom (q : HI.Site L) : Mom q (nq n q : Matrix n n ℂ) := four_mom q _ SysN.nx_U
lemma nq0 : (nq n (0 : HI.Site L) : Matrix n n ℂ) = ((Nn L)⁻¹ : ℂ) • (SysN.toSys (L := L) (n := n)).N := by
  unfold nq; rw [SysN.nx_N]; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul]
lemma nx_chg (x : HI.Site L) : Chg L 0 (nx n x : Matrix n n ℂ) := chg0.mpr (by rw [SysN.nx_N, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => SysN.nx_cc y x)
lemma nq_chg (q : HI.Site L) : Chg L 0 (nq n q : Matrix n n ℂ) := (Chg.sum _ fun x => (nx_chg x).smul _).smul _
lemma bs_chg (x : HI.Site L) : Chg L (-1) (bs L n x) := by
  have h := (SysN.toSys (L := L) (n := n)).Nb x; unfold Chg; refine h.trans ?_; push_cast; rfl
lemma nx_br (x z : HI.Site L) : brk (nx n x : Matrix n n ℂ) (bs L n z)ᴴ = if x = z then (bs L n z)ᴴ else 0 := by
  unfold brk; split_ifs with h
  · subst h; rw [nx_bs, bs_nx, sub_zero]
  · rw [nx_c h, sub_self]
lemma bqs (q : HI.Site L) : (bq n q)ᴴ = ((Nn L)⁻¹ : ℂ) • ∑ z, chi q z • (bs L n z)ᴴ := by
  unfold bq bp; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, Complex.star_def, Complex.conj_conj]
lemma nqs (k : HI.Site L) : (nq n k : Matrix n n ℂ)ᴴ = nq n (-k) := by
  unfold nq; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, nx_h, Complex.star_def, chi_negl]
lemma brk_suml' {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : brk (∑ i ∈ s, A i) B = ∑ i ∈ s, brk (A i) B := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
lemma brk_sumr' {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : brk B (∑ i ∈ s, A i) = ∑ i ∈ s, brk B (A i) := by
  unfold brk; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
lemma brk_sml (z : ℂ) (A B : Matrix n n ℂ) : brk (z • A) B = z • brk A B := by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
/-- `[n_k, b_q†] = b_{q-k}†/N` -/
lemma nq_bs (k q : HI.Site L) : brk (nq n k : Matrix n n ℂ) (bq n q)ᴴ = ((Nn L)⁻¹ : ℂ) • (bq n (q - k))ᴴ := by
  rw [bqs, bqs, brk_smul']; congr 1; unfold nq; rw [brk_sml, brk_suml']
  have : ∀ x : HI.Site L, brk (conj (chi k x) • (nx n x : Matrix n n ℂ)) (∑ z, chi q z • (bs L n z)ᴴ) = chi (q - k) x • (bs L n x)ᴴ := fun x => by
    rw [brk_sml, brk_sumr', Finset.sum_eq_single x]
    · rw [brk_smul', nx_br, if_pos rfl, smul_smul, sub_eq_add_neg, chi_add', chi_negl, mul_comm]
    · intro z _ hz; rw [brk_smul', nx_br, if_neg (Ne.symm hz), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [this]
lemma nq_b (k q : HI.Site L) : brk (nq n k : Matrix n n ℂ) (bq n q) = (-((Nn L)⁻¹ : ℂ)) • bq n (q + k) := by
  have h := congrArg conjTranspose (nq_bs (n := n) (-k) q)
  rw [brk_star, conjTranspose_conjTranspose, nqs, neg_neg, conjTranspose_smul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def, Complex.conj_ofReal, sub_neg_eq_add] at h
  rw [neg_smul, ← h]; unfold brk; abel
lemma nq_comm (k k' : HI.Site L) : (nq n k : Matrix n n ℂ) * nq n k' = nq n k' * nq n k := by
  have : ∀ x y : HI.Site L, (nx n x : Matrix n n ℂ) * nx n y = nx n y * nx n x := fun x y => SysN.nx_cc x y
  have c : ∀ x y : HI.Site L, Commute (nx n x : Matrix n n ℂ) (nx n y) := this
  have : Commute (nq n k : Matrix n n ℂ) (nq n k') := by
    unfold nq; exact ((Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ((c x y).smul_left _).smul_right _).smul_left _).smul_right _
  exact this
lemma nq_inv (z : HI.Site L) : (nx n z : Matrix n n ℂ) = ∑ k, chi k z • nq n k := bp_inv (b := (nx n : HI.Site L → Matrix n n ℂ)) z

/-! ## Parseval -/
lemma pars_op (Z : HI.Site L → Matrix n n ℂ) : ∑ z, (∑ q, chi q z • Z q)ᴴ * (∑ q, chi q z • Z q) = (Nn L : ℂ) • ∑ q, (Z q)ᴴ * Z q := by
  have : ∀ z, (∑ q, chi q z • Z q)ᴴ * (∑ q, chi q z • Z q) = ∑ q, ∑ q', chi (q' - q) z • ((Z q)ᴴ * Z q') := fun z => by
    rw [conjTranspose_sum, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, sub_eq_add_neg, chi_add', chi_negl, mul_comm]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single q]
  · rw [← Finset.sum_smul, chi_sum_x, if_pos (sub_self q)]
  · intro q' _ h; rw [← Finset.sum_smul, chi_sum_x, if_neg (sub_ne_zero.mpr h), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
variable {ρ : Matrix n n ℂ}
lemma pars_a (st : IsState ρ) (Z : HI.Site L → Matrix n n ℂ) : ∑ z, sn ρ (∑ q, chi q z • Z q) ^ 2 = Nn L * ∑ q, sn ρ (Z q) ^ 2 := by
  simp only [sn_sq st]; rw [← Complex.re_sum, ← ex_sum', pars_op, ex_smul', Complex.re_ofReal_mul, ex_sum', Complex.re_sum]
lemma pars_b (st : IsState ρ) (X : HI.Site L → Matrix n n ℂ) : ∑ k, sn ρ (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • X x) ^ 2 = (Nn L)⁻¹ * ∑ x, sn ρ (X x) ^ 2 := by
  have N0 := Nn_pos (L := L)
  have h := pars_a st X
  have e : ∀ k, sn ρ (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • X x) ^ 2 = ((Nn L)⁻¹)^2 * sn ρ (∑ x, chi x (-k) • X x) ^ 2 := fun k => by
    rw [sn_smul st, mul_pow, nNi]; congr 4; funext x; rw [chi_symm x (-k), chi_negl]
  simp only [e]; rw [← Finset.mul_sum, show ∑ k : HI.Site L, sn ρ (∑ x, chi x (-k) • X x) ^ 2 = _ from Equiv.sum_comp (Equiv.neg (HI.Site L)) fun k => sn ρ (∑ x, chi x k • X x) ^ 2, h]
  field_simp

/-! ## centred densities -/
def nuR (ρ : Matrix n n ℂ) : ℝ := (ex ρ (nq n (0 : HI.Site L))).re
/-- `n_k - δ_{k0} ν` -/
def nt (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (ν : ℝ) (k : HI.Site L) : Matrix n n ℂ := nq n k - (if k = 0 then (ν:ℂ) else 0) • 1
lemma nt_ne {ν : ℝ} {k : HI.Site L} (h : k ≠ 0) : nt n ν k = nq n k := by unfold nt; rw [if_neg h, zero_smul, sub_zero]
lemma nt_four (ν : ℝ) (k : HI.Site L) : nt n ν k = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi k x) • (nx n x - (ν:ℂ) • 1) := by
  unfold nt nq; simp only [smul_sub]; rw [Finset.sum_sub_distrib, smul_sub]; congr 1
  simp only [smul_smul]; rw [← Finset.sum_smul, ← Finset.sum_mul, smul_smul, ← map_sum, chi_sum_x]; congr 1
  split_ifs
  · rw [Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ NnC, one_mul]
  · simp
lemma nt_inv (ν : ℝ) (z : HI.Site L) : (nx n z : Matrix n n ℂ) - (ν:ℂ) • 1 = ∑ k, chi k z • nt n ν k := by
  unfold nt; simp only [smul_sub]; rw [Finset.sum_sub_distrib, ← nq_inv]; congr 1
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, chi_symm, chi_zero, one_smul]
  · intro k _ h; rw [if_neg h, zero_smul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma nts (ν : ℝ) (k : HI.Site L) : (nt n ν k)ᴴ = nt n ν (-k) := by
  unfold nt; rw [conjTranspose_sub, nqs, conjTranspose_smul, conjTranspose_one]; congr 2
  by_cases h : k = 0
  · rw [if_pos h, if_pos (by rw [h, neg_zero]), Complex.star_def, Complex.conj_ofReal]
  · rw [if_neg h, if_neg (neg_ne_zero.mpr h), star_zero]
lemma brk_1l (z : ℂ) (A B : Matrix n n ℂ) : brk (A - z • 1) B = brk A B := by unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
lemma nt_bs (ν : ℝ) (k q : HI.Site L) : brk (nt n ν k) (bq n q)ᴴ = ((Nn L)⁻¹ : ℂ) • (bq n (q - k))ᴴ := by unfold nt; rw [brk_1l, nq_bs]
lemma nt_b (ν : ℝ) (k q : HI.Site L) : brk (nt n ν k) (bq n q) = (-((Nn L)⁻¹ : ℂ)) • bq n (q + k) := by unfold nt; rw [brk_1l, nq_b]
lemma nt_comm (ν : ℝ) (k k' : HI.Site L) : nt n ν k * nt n ν k' = nt n ν k' * nt n ν k := by
  have h : Commute (nq n k : Matrix n n ℂ) (nq n k') := nq_comm k k'
  have : Commute (nt n ν k) (nt n ν k') := by
    unfold nt; exact (h.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))
  exact this
lemma nt_mom (ν : ℝ) (k : HI.Site L) : Mom k (nt n ν k) := by
  by_cases h : k = 0
  · subst h; unfold nt; exact (nq_mom 0).sub (one_mom.smul _)
  · rw [nt_ne h]; exact nq_mom k
lemma nt_chg (ν : ℝ) (k : HI.Site L) : Chg L 0 (nt n ν k) := by unfold nt; exact (nq_chg k).sub (one_chg.smul _)
lemma sn_nts (st : IsState ρ) (ν : ℝ) (k : HI.Site L) : sn ρ (nt n ν (-k)) = sn ρ (nt n ν k) := by
  unfold sn; rw [nts, nts, neg_neg, nt_comm]
lemma nc_le {ν : ℝ} (h1 : |ν| ≤ 3) (x : HI.Site L) : opN ((nx n x : Matrix n n ℂ) - (ν:ℂ) • 1) ≤ 6 := by
  rw [sub_eq_add_neg, ← neg_smul]
  have a := nx_le (n := n) x
  have b : opN ((-(ν:ℂ)) • (1 : Matrix n n ℂ)) ≤ 3 := by
    refine (opN_smul' _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; have := mul_le_mul h1 (opN_iso (U := (1 : Matrix n n ℂ)) (by rw [conjTranspose_one, one_mul])) (opN_nonneg _) (by norm_num); linarith
  exact (opN_add _ _).trans (by linarith)
/-- total mass of the modes -/
lemma r_tot (st : IsState ρ) {ν : ℝ} (h1 : |ν| ≤ 3) : ∑ k : HI.Site L, sn ρ (nt n ν k) ^ 2 ≤ 36 := by
  have N0 := Nn_pos (L := L)
  simp only [nt_four]; rw [pars_b st fun x => nx n x - (ν:ℂ) • 1, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun _ => (36:ℝ)) fun x _ => ?_).trans (le_of_eq ?_)
  · have := (sn_le st _).trans (nc_le h1 x); have := pow_le_pow_left₀ (sn_nn _) this 2; linarith
  · rw [Finset.sum_const, nsmul_eq_mul, card_N]
lemma b_tot (st : IsState ρ) : ∑ k : HI.Site L, sn ρ (bq n k) ^ 2 ≤ 1 := by
  have N0 := Nn_pos (L := L)
  have := pars_b st (bs L n); rw [show ∑ k : HI.Site L, sn ρ (bq n k) ^ 2 = _ from this, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun x _ => ?_).trans (le_of_eq ?_)
  · exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (bs_le x))
  · rw [Finset.sum_const, nsmul_eq_mul, card_N]
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.r_tot
#print axioms FH.HX.Pe.nt_bs
