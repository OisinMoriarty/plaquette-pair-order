/-
FH.HX_XG: Parseval, (H28) in the form used by the wedge (`wdOf`) and functions of `P`, for an abstract system; port of FH.HX_TJ, FH.HX_TK, FH.HX_TQ.
-/
import FH.HX_XB
import FH.HX_XE
import FH.HX_TQ

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (h28_num)

section W
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Sys L n]
lemma bs_le (x : HI.Site L) : opN (bs L n x) ≤ 1 := Sys.b1 x
/-- Parseval -/
lemma pars1 : ∑ q, (bp (bs L n) q)ᴴ * bp (bs L n) q = ((Nn L)⁻¹:ℂ) • ∑ x, (bs L n x)ᴴ * bs L n x := by
  have : ∀ q : HI.Site L, (bp (bs L n) q)ᴴ * bp (bs L n) q = ∑ x, ∑ y, (((Nn L)⁻¹:ℂ) * ((Nn L)⁻¹:ℂ) * chi q (x - y)) • ((bs L n x)ᴴ * bs L n y) := fun q => by
    unfold bp; rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]; congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, chi_conj, sub_eq_add_neg, chi_add]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single x]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, sub_self, if_pos rfl]; congr 1; have := NnC (L := L); field_simp
  · intro y _ hy; rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, if_neg (sub_ne_zero.mpr (Ne.symm hy)), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma pars2 : ∑ q, bp (bs L n) q * (bp (bs L n) q)ᴴ = ((Nn L)⁻¹:ℂ) • ∑ x, bs L n x * (bs L n x)ᴴ := by
  have : ∀ q : HI.Site L, bp (bs L n) q * (bp (bs L n) q)ᴴ = ∑ x, ∑ y, (((Nn L)⁻¹:ℂ) * ((Nn L)⁻¹:ℂ) * chi q (y - x)) • (bs L n x * (bs L n y)ᴴ) := fun q => by
    unfold bp; rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]; congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, chi_conj, sub_eq_add_neg, chi_add, mul_comm (chi q (-x))]
  simp only [this]; rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single x]
  · rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, sub_self, if_pos rfl]; congr 1; have := NnC (L := L); field_simp
  · intro y _ hy; rw [← Finset.sum_smul, ← Finset.mul_sum, chi_sum_q, if_neg (sub_ne_zero.mpr hy), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma avg_le (F : HI.Site L → Matrix n n ℂ) (h : ∀ x, opN (F x) ≤ 1) : opN (((Nn L)⁻¹:ℂ) • ∑ x, F x) ≤ 1 := by
  refine (opN_smul' _ _).trans ?_
  rw [nNi, inv_mul_le_iff₀ Nn_pos, mul_one]
  refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_one]
lemma pars_sn {ρ : Matrix n n ℂ} (hs : IsState ρ) (g : Matrix n n ℂ) : ∑ q, (sn ρ (bp (bs L n) q * g)^2 + sn ρ ((bp (bs L n) q)ᴴ * g)^2) ≤ 2 * sn ρ g ^ 2 := by
  have e : ∀ A : HI.Site L → Matrix n n ℂ, opN (∑ q, (A q)ᴴ * A q) ≤ 1 → ∑ q, sn ρ (A q * g)^2 ≤ sn ρ g ^ 2 := fun A hA => by
    have : ∑ q, sn ρ (A q * g)^2 = (ex ρ (gᴴ * (∑ q, (A q)ᴴ * A q) * g)).re := by
      rw [Finset.mul_sum, Finset.sum_mul, ex_sum', Complex.re_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [sn_sq hs, conjTranspose_mul]; simp only [mul_assoc]
    rw [this]; refine (Complex.re_le_norm _).trans ((sn_cs3 hs _ _ _).trans ?_)
    rw [pow_two]; exact mul_le_of_le_one_left (mul_nonneg (sn_nn _) (sn_nn _)) hA
  rw [Finset.sum_add_distrib]
  have h1 := e (fun q => bp (bs L n) q) (by rw [pars1]; exact avg_le _ fun x => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bs_le _)) (opN_nonneg _) (bs_le _)))
  have h2 := e (fun q => (bp (bs L n) q)ᴴ) (by
    simp only [conjTranspose_conjTranspose]; rw [pars2]
    exact avg_le _ fun x => (opN_mul _ _).trans (mul_le_one₀ (bs_le _) (opN_nonneg _) ((opN_star_le _).trans (bs_le _))))
  linarith
/-- (H1) for the pure model with constant `Cz` -/
def Hz (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] [Sys L n] (β M Cz : ℝ) : Prop := ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hs L n) - (h:ℂ) • Jj (bs L n) j) ≤ Real.exp (β * (Cz * (M⁻¹)^4)) * pf β (two (Hs L n))

variable {β : ℝ}
lemma dG_sn (hβ : 0 < β) (X : Matrix n n ℂ) : dG β (Hs L n) X = sn (rG β (Hs L n)) X ^ 2 := by rw [sn_sq (rG_state Hs_h β)]; unfold dG; rw [gib_rG]
lemma EG_ex (X : Matrix n n ℂ) : EG β (Hs L n) X = (ex (rG β (Hs L n)) (Xᴴ * brk (Hs L n) X)).re := by unfold EG; rw [gib_rG]; rfl
lemma EG_low (hβ : 0 < β) (hN : Nn L ≤ β) (X : Matrix n n ℂ) {b : ℝ} (hb : sn (rG β (Hs L n)) Xᴴ ≤ b) : -(b^2 * (Nn L)⁻¹) ≤ EG β (Hs L n) X := by
  have h := (H_2_2_proof _ (Hs L n) X β Hs_h hβ).1
  refine le_trans (neg_le_neg ?_) h
  rw [dG_sn hβ, div_eq_mul_inv]
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine mul_le_mul (pow_le_pow_left₀ (sn_nn _) hb 2) (inv_anti₀ Nn_pos (hN.trans ?_)) (by positivity) (sq_nonneg _)
  exact le_mul_of_one_le_left hβ.le e1
set_option maxHeartbeats 1000000 in
theorem wdOf {φ φ' : ℝ → ℝ} {c Cz M : ℝ} (hc : 1 ≤ c) (hz0 : 0 ≤ Cz) (hL : 4 ≤ L) (hβ : Nn L ≤ β) (hM : 0 < M) (hML : M^4 = L) (hz : Hz L n β M Cz)
    (K : Cut c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hs L n)) (Hs L n) (gP L n φ) (gP L n φ')) (Le : ∀ q, Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hs L n)) (Hs L n) (gP L n φ) (gP L n φ') (bp (bs L n) q) ∧ Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hs L n)) (Hs L n) (gP L n φ) (gP L n φ') (bp (bs L n) q)ᴴ)
    (hp : ((Nn L)⁻¹)^4 ≤ dG β (Hs L n) (gP L n φ)) (hpp : dG β (Hs L n) (gP L n φ') ≤ M * dG β (Hs L n) (gP L n φ)) :
    ∃ J : HI.Site L → ℝ, Wd (7 * c^2 + 8 + Cz) β M (gP L n φ) J := by
  have hN := Nn_pos (L := L)
  have β0 : 0 < β := hN.trans_le hβ
  have hNM : Nn L = M^8 := by unfold Nn; rw [← hML]; ring
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have M1 : 1 ≤ M := by
    by_contra h; push_neg at h
    have : M^4 < 1 := pow_lt_one₀ hM.le h (by norm_num)
    linarith
  set m := M⁻¹ with hm
  have m0 : 0 < m := inv_pos.mpr hM
  have m1 : m ≤ 1 := inv_le_one_of_one_le₀ M1
  have mM : m * M = 1 := inv_mul_cancel₀ hM.ne'
  have κm : (Nn L)⁻¹ = m^8 := by rw [hNM, hm, inv_pow]
  have st := rG_state (Hs_h (L := L) (n := n)) β
  set ρ := rG β (Hs L n) with hρ
  set g := gP L n φ
  set g' := gP L n φ'
  rw [dG_sn β0, ← hρ] at hp hpp; rw [dG_sn β0, ← hρ] at hpp
  set κ := (Nn L)⁻¹
  have k0 : 0 < κ := inv_pos.mpr hN
  have k1 : κ ≤ 1 := by rw [κm]; exact pow_le_one₀ m0.le m1
  have kM : κ * M = m^7 := by rw [κm]; calc _ = m^7 * (m * M) := by ring
                                      _ = _ := by rw [mM, mul_one]
  have p0 : 0 < sn ρ g ^ 2 := lt_of_lt_of_le (by positivity) hp
  have p'0 : 0 < sn ρ g' ^ 2 := by
    have : 0 < sn ρ g := by have := sn_nn (ρ := ρ) g; by_contra h; have : sn ρ g = 0 := by linarith
                            rw [this] at p0; simp at p0
    have h2 : sn ρ g ≤ sn ρ g' := by
      calc sn ρ g = sn ρ (g * g') := by rw [K.gg]
        _ ≤ _ := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) K.g1)
    exact pow_pos (this.trans_le h2) 2
  obtain ⟨J, hJd⟩ : ∃ J : HI.Site L → ℝ, ∀ q, J q = (sn ρ (bp (bs L n) q * g')^2 + sn ρ ((bp (bs L n) q)ᴴ * g')^2) / sn ρ g' ^ 2 := ⟨_, fun _ => rfl⟩
  have J0 : ∀ q, 0 ≤ J q := fun q => by rw [hJd]; exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) p'0.le
  have Js : ∑ q, J q ≤ 2 := by rw [Finset.sum_congr rfl fun q _ => hJd q, ← Finset.sum_div, div_le_iff₀ p'0]; exact pars_sn st g'
  have J2 : ∀ q, J q ≤ 2 := fun q => (Finset.single_le_sum (fun q _ => J0 q) (Finset.mem_univ q)).trans Js
  have JJ : ∀ q, sn ρ (bp (bs L n) q * g')^2 + sn ρ ((bp (bs L n) q)ᴴ * g')^2 = J q * sn ρ g' ^ 2 := fun q => by rw [hJd, div_mul_cancel₀ _ p'0.ne']
  have C0e : 7 * c^2 + 8 ≤ 7 * c^2 + 8 + Cz := by linarith
  have up : ∀ q, sn ρ g ^ 2 * (2 * (7 * c^2 + 8) * κ + (7 * c^2 + 8) * m^7 * Real.sqrt (J q)) ≤ dG β (Hs L n) g * (2 * (7 * c^2 + 8 + Cz) * m^8 + (7 * c^2 + 8 + Cz) * m^7 * Real.sqrt (J q)) := fun q => by
    rw [dG_sn β0, κm]
    have r0 := Real.sqrt_nonneg (J q)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) p0.le
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C0e (by positivity)) r0
  refine ⟨J, ⟨by nlinarith, hL, hM, hML, hβ, K.g1, gP_chg _, gP_mom _, by rw [dG_sn β0]; exact hp, ?_, J0, Js, fun q => ?_, fun q => ?_, fun j h hh => ?_⟩⟩
  · -- energy of the filter
    have h2 := congrArg Complex.re (H_2_2_proof _ (Hs L n) g β Hs_h β0).2
    rw [Complex.ofReal_re, K.gh, gib_rG] at h2
    have h3 := (cut_E st Hs_h K).trans (add_le_add_right ((mul_le_mul_of_nonneg_left K.gC (sn_nn _)).trans (le_of_eq (by ring : _ = c * κ * sn ρ g' ^ 2))) _)
    have h4 : EG β (Hs L n) g ≤ 1/2 * (c * κ * sn ρ g' ^ 2 + 2 * (c * κ^5)) := by linarith
    rw [dG_sn β0]
    refine h4.trans ?_
    have a1 : κ * sn ρ g' ^ 2 ≤ m^7 * sn ρ g ^ 2 := by
      calc _ ≤ κ * (M * sn ρ g ^ 2) := mul_le_mul_of_nonneg_left hpp k0.le
        _ = κ * M * sn ρ g ^ 2 := by ring
        _ = _ := by rw [kM]
    have a2 : κ^5 ≤ m^7 * sn ρ g ^ 2 := by
      calc κ^5 = κ * κ^4 := by ring
        _ ≤ m^7 * sn ρ g ^ 2 := mul_le_mul (by rw [κm]; exact pow_le_pow_of_le_one m0.le m1 (by norm_num)) hp (by positivity) (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ c by linarith)
    have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ c by linarith)
    have b3 : 2 * c * (m^7 * sn ρ g ^ 2) ≤ (7 * c^2 + 8 + Cz) * (m^7 * sn ρ g ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have : 0 ≤ c * (m^7 * sn ρ g ^ 2) := by positivity
    linarith
  · refine le_trans ?_ (up q)
    have h1 := letter_E st Hs_h K (Le q).1 (Le q).2
    have lw := low_sn (A := (bp (bs L n) q)ᴴ) st K (by rw [conjTranspose_conjTranspose]; exact (Le q).1)
    rw [conjTranspose_conjTranspose] at lw
    have h2 := EG_low β0 hβ ((bp (bs L n) q)ᴴ * g) lw
    rw [← EG_ex, ← EG_ex] at h1
    refine h28_num (a1 := sn ρ ((bp (bs L n) q)ᴴ * g')) (a2 := sn ρ (bp (bs L n) q * g')) (M := M) (s' := sn ρ g') hc k0 k1 hp hpp rfl (sn_nn _) kM (pow_le_one₀ m0.le m1) m0.le (sn_nn _) (sn_nn _) (by rw [← JJ q]; ring) (J0 q) (J2 q) ?_ h2
    rw [add_comm (sn ρ ((bp (bs L n) q)ᴴ * g'))]; exact h1
  · refine le_trans ?_ (up q)
    have h1 := letter_E st Hs_h K (Le q).1 (Le q).2
    have lw := low_sn (A := bp (bs L n) q) st K (Le q).2
    have h2 := EG_low β0 hβ (bp (bs L n) q * g) lw
    rw [← EG_ex, ← EG_ex, add_comm (EG β (Hs L n) (bp (bs L n) q * g))] at h1
    exact h28_num (a1 := sn ρ (bp (bs L n) q * g')) (a2 := sn ρ ((bp (bs L n) q)ᴴ * g')) (M := M) (s' := sn ρ g') hc k0 k1 hp hpp rfl (sn_nn _) kM (pow_le_one₀ m0.le m1) m0.le (sn_nn _) (sn_nn _) (JJ q) (J0 q) (J2 q) h1 h2
  · refine (hz j h hh).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) β0.le)) (pf_pos (two_he Hs_h) β).le)
    nlinarith
/-- positivity of functions of `P` -/
lemma gP_nn {ρ : Matrix n n ℂ} (st : IsState ρ) {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) : 0 ≤ (ex ρ (gP L n h)).re := by
  have e : gP L n h = (gP L n fun t => Real.sqrt (h t))ᴴ * gP L n fun t => Real.sqrt (h t) := by
    rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
  rw [e]; exact ex_sq_nn st _
lemma gP_mono {ρ : Matrix n n ℂ} (st : IsState ρ) {h h' : ℝ → ℝ} (e : ∀ t, h t ≤ h' t) : (ex ρ (gP L n h)).re ≤ (ex ρ (gP L n h')).re := by
  have := gP_nn (L := L) st (h := fun t => h' t - h t) fun t => sub_nonneg.mpr (e t)
  have k : gP L n (fun t => h' t - h t) = gP L n h' - gP L n h := by rw [gP_fn, gP_fn, gP_fn, fnP_sub]
  rw [k, ex_sub', Complex.sub_re] at this; linarith
lemma gP_one : gP L n (fun _ => 1) = 1 := by rw [gP_fn, fnP_one]
lemma dG_gP (β : ℝ) (φ : ℝ → ℝ) : dG β (Hs L n) (gP L n φ) = (ex (rG β (Hs L n)) (gP L n fun t => φ t * φ t)).re := by
  unfold dG; rw [gib_rG, gP_fn, fnP_h, fnP_mul]; rfl
lemma dG_one (β : ℝ) : dG β (Hs L n) (1 : Matrix n n ℂ) = 1 := by
  unfold dG; rw [gib_rG, conjTranspose_one, one_mul]; unfold ex; rw [mul_one, (rG_state Hs_h β).tr]; simp
lemma gP_id : gP L n (fun t => t) = Pop (bs L n) := by unfold gP; exact fcal_id Pop_h
/-- the zero mode under a low filter -/
lemma dG_b0 (β : ℝ) {φ : ℝ → ℝ} {a : ℝ} (h : ∀ t, a < t → φ t = 0) : dG β (Hs L n) (bp (bs L n) 0 * gP L n φ) ≤ a * dG β (Hs L n) (gP L n φ) := by
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have e : dG β (Hs L n) (bp (bs L n) 0 * gP L n φ) = (ex (rG β (Hs L n)) (gP L n fun t => φ t * (t * φ t))).re := by
    unfold dG; rw [gib_rG, conjTranspose_mul, mul_assoc, ← mul_assoc (bp (bs L n) 0)ᴴ, show (bp (bs L n) 0)ᴴ * bp (bs L n) 0 = Pop (bs L n) from rfl, ← gP_id, gP_fn, gP_fn, fnP_h, fnP_mul, fnP_mul]; rfl
  have e2 : a * dG β (Hs L n) (gP L n φ) = (ex (rG β (Hs L n)) (gP L n fun t => a * (φ t * φ t))).re := by
    rw [dG_gP, ← Complex.re_ofReal_mul, ← ex_smul']; congr 2
    have : gP L n (fun t => a * (φ t * φ t)) = gP L n (fun _ => a) * gP L n (fun t => φ t * φ t) := by rw [gP_fn, gP_fn, gP_fn, fnP_mul]
    have k : gP L n (fun _ => a) = (a:ℂ) • 1 := by unfold gP; rw [fcal_def Pop_h, show (diagonal fun i => (a:ℂ)) = (a:ℂ) • (1 : Matrix n n ℂ) from (smul_one_eq_diagonal _).symm, mul_smul_comm, mul_one, smul_mul_assoc, eU_mul]
    rw [this, k, smul_mul_assoc, one_mul]
  rw [e, e2]; refine gP_mono st fun t => ?_
  by_cases k : a < t
  · rw [h t k]; simp
  · nlinarith [mul_self_nonneg (φ t)]
end W
end FH.HX.Pe
#print axioms FH.HX.Pe.pars_sn
#print axioms FH.HX.Pe.wdOf
#print axioms FH.HX.Pe.dG_b0
