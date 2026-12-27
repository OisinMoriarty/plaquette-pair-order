/-
FH.HX_XL: **Proposition H.15 for the electron model**: `H15F`: for every `C_T1` there are `K, x1, L1` with (H24) for `ε, |μ| ≤ x1`, `L ≥ L1`, `β ≥ N`, given (H1) at `h = N^{-3/4}`.
-/
import FH.HX_XK

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr KW KW_nn fin_thr pig)

/-- the filters: 132 cut-offs between 0.005 and 0.01 -/
def fw : ℝ := 0.005/260
lemma fw0 : 0 < fw := by unfold fw; norm_num
def fh (i : ℕ) (t : ℝ) : ℝ := 1 - stp ((t - (0.005 + 2 * i * fw)) / fw)
lemma fh_one {i : ℕ} {t : ℝ} (h : t ≤ 0.005 + 2 * i * fw) : fh i t = 1 := by
  unfold fh; rw [stp_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) fw0.le
lemma fh_zero {i : ℕ} {t : ℝ} (h : 0.005 + 2 * i * fw + fw ≤ t) : fh i t = 0 := by
  unfold fh; rw [stp_one, sub_self]; rw [le_div_iff₀ fw0]; linarith
lemma fh_b (i : ℕ) (t : ℝ) : 0 ≤ fh i t ∧ fh i t ≤ 1 := by unfold fh; constructor <;> linarith [stp_nn ((t - (0.005 + 2 * i * fw)) / fw), stp_le ((t - (0.005 + 2 * i * fw)) / fw)]
lemma fh_pr (i : ℕ) : Pr (fh i) (fh (i+1)) fw where
  w0 := fw0
  sm := by unfold fh; exact contDiff_const.sub (stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  b := fh_b i
  b' := fh_b (i+1)
  one := fun t h => fh_one (by
    have w0 := fw0
    by_contra k; push_neg at k; push_cast at k; exact h (fh_zero (by linarith)))
  sep := fun s t h h' => by
    have w0 := fw0
    have a : s < 0.005 + 2 * i * fw + fw := by by_contra k; exact h (fh_zero (not_lt.mp k))
    have b : 0.005 + 2 * ((i+1 : ℕ):ℝ) * fw < t := by by_contra k; exact h' (fh_one (not_lt.mp k))
    push_cast at b; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

section M
variable {D : Local} (hD : D.Good)
include hD
/-- a run of four filters with bounded ratios contradicts the seed -/
lemma one_run {φ0 φ1 φ2 φ3 : ℝ → ℝ} {w : ℝ} (p01 : Pr φ0 φ1 w) (p12 : Pr φ1 φ2 w) (p23 : Pr φ2 φ3 w) (hs : ∀ t, (0.01:ℝ) < t → φ0 t = 0) {CT : ℝ} (hCT : 0 ≤ CT) : ∃ x1 : ℝ, 0 < x1 ∧ ∃ L1 : ℕ, ∀ ε, 0 < ε → ε ≤ x1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ x1 → ∀ β, Nn L ≤ β →
    ∀ M : ℝ, 1 ≤ M → M^4 = L → (∀ j, H1at D CT ε μ β (hN L) L j) → ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) → dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ3) ≤ M * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) → False := by
  obtain ⟨c, e1, hc, he1, he1', H⟩ := boot hD p01 p12 p23
  obtain ⟨μ1, e2, h1, h1', h2, h2', L1, S⟩ := seedF hD (C0 := 7 * c^2 + 8 + CT) (by nlinarith)
  refine ⟨min μ1 (min e1 e2), lt_min h1 (lt_min he1 h2), max L1 4, fun ε e0 el L nz hev hL μ hμ β hβ M hM1 hML hH1 hp hpp => ?_⟩
  have m1 := min_le_left μ1 (min e1 e2); have m2 := (min_le_right μ1 (min e1 e2)).trans (min_le_left _ _); have m3 := (min_le_right μ1 (min e1 e2)).trans (min_le_right _ _)
  have L4 := (le_max_right _ _).trans hL
  have N0 := Nn_pos (L := L)
  have hM : 0 < M := by linarith
  have β0 := N0.trans_le hβ
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  have ds : ∀ X : FOp L, dG β (Hmu D L ε μ) X = sn (rG β (Hmu D L ε μ)) X ^ 2 := fun X => by rw [sn_sq st]; unfold dG; rw [gib_rG]
  have mo : dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ1) ≤ dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ3) := by rw [ds, ds]; exact (sn_pr hD p12 st).trans (sn_pr hD p23 st)
  obtain ⟨K, Le⟩ := H ε e0 (el.trans m2) L nz hev L4 μ ((hμ.trans m1).trans h1') β hβ M hM1 (by unfold Nn; rw [← hML]; ring) hp hpp
  letI := sysF hD (L := L) ε μ
  obtain ⟨J, W⟩ := wdOf (n := Fock L) (φ := φ0) (φ' := φ1) hc hCT L4 hβ hM hML (Hz_of hD β0 hM hML hH1) K Le hp (mo.trans hpp)
  have a := S ε e0 (el.trans m3) L nz hev ((le_max_left _ _).trans hL) β μ M _ J (hμ.trans m1) W
  have b := dG_b0 (L := L) (n := Fock L) β hs
  have p0 : 0 < dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) := lt_of_lt_of_le (by positivity) hp
  have b' : dG β (Hmu D L ε μ) (bp D.bF 0 * fnP (bp D.bF 0) φ0) ≤ 0.01 * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) := b
  have a' : 0.0301 * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) ≤ dG β (Hmu D L ε μ) (bp D.bF 0 * fnP (bp D.bF 0) φ0) := a
  linarith
/-- low mass, the first line of (H24) -/
lemma lowF {CT : ℝ} (hCT : 0 ≤ CT) : ∃ x1 : ℝ, 0 < x1 ∧ ∃ L1 : ℕ, ∀ ε, 0 < ε → ε ≤ x1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ x1 → ∀ β, Nn L ≤ β → (∀ j, H1at D CT ε μ β (hN L) L j) →
    (HI.gib β (Hmu D L ε μ) (HI.fcal (Pop D.bF) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0)).re ≤ ((Nn L)^4)⁻¹ := by
  obtain ⟨x1, h1, L1, A⟩ := fin_thr (fun i x L => ∀ ε μ, 0 < ε → ε ≤ |x| → |μ| ≤ |x| → ∀ _ : NeZero L, Even L → ∀ β M : ℝ, i < 32 → Nn L ≤ β → 1 ≤ M → M^4 = L → (∀ j, H1at D CT ε μ β (hN L) L j) →
      ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) (fnP (bp D.bF 0) (fh (4*i))) → dG β (Hmu D L ε μ) (fnP (bp D.bF 0) (fh (4*i+3))) ≤ M * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) (fh (4*i))) → False) (fun i => by
    by_cases hi : i < 32
    · obtain ⟨x1, h1, L1, S⟩ := one_run hD (fh_pr (4*i)) (fh_pr (4*i+1)) (fh_pr (4*i+2)) (fun t ht => fh_zero (by
        have w0 := fw0
        have : (((4*i : ℕ)):ℝ) ≤ 124 := by exact_mod_cast (by omega : 4*i ≤ 124)
        have := mul_le_mul_of_nonneg_right this w0.le
        have e : fw = 0.005/260 := rfl
        nlinarith)) hCT
      exact ⟨x1, h1, L1, fun x hx L hL ε μ e0 el hμ nz hev β M _ hβ hM hML hH => S ε e0 (el.trans hx) L nz hev hL μ (hμ.trans hx) β hβ M hM hML hH⟩
    · exact ⟨1, one_pos, 0, fun μ _ L _ _ _ _ _ _ _ _ β M h => absurd h hi⟩) 32
  refine ⟨x1, h1, max L1 4, fun ε e0 el L nz hev hL μ hμ β hβ hH1 => ?_⟩
  have L4r : (4:ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  have ax : |x1| = x1 := abs_of_pos h1
  have N0 := Nn_pos (L := L)
  have hH := Hmu_herm D L ε μ
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state hH β
  obtain ⟨M, hM1, hML⟩ : ∃ M : ℝ, 1 ≤ M ∧ M^4 = L := by
    refine ⟨Real.sqrt (Real.sqrt L), ?_, ?_⟩
    · rw [Real.one_le_sqrt, Real.one_le_sqrt]; linarith
    · rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have NM : (Nn L)^4 = M^32 := by unfold Nn; rw [← hML]; ring
  letI := sysF hD (L := L) ε μ
  have dg : ∀ φ : ℝ → ℝ, dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ) = (ex (rG β (Hmu D L ε μ)) (gP L (Fock L) fun t => φ t * φ t)).re := fun φ => dG_gP (L := L) (n := Fock L) β φ
  by_contra hcon; push_neg at hcon
  rw [gib_rG, show (HI.fcal (Pop D.bF) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0) = gP L (Fock L) (fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0) by
      unfold gP; congr 1; funext t; rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]] at hcon
  have ds : ∀ X : FOp L, dG β (Hmu D L ε μ) X = sn (rG β (Hmu D L ε μ)) X ^ 2 := fun X => by rw [sn_sq st]; unfold dG; rw [gib_rG]
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun i => dG β (Hmu D L ε μ) (fnP (bp D.bF 0) (fh (4*i))) := ⟨_, rfl⟩
  have pi : ∀ i, p i = dG β (Hmu D L ε μ) (fnP (bp D.bF 0) (fh (4*i))) := fun i => by rw [hp]
  have p0 : ((Nn L)^4)⁻¹ < p 0 := hcon.trans_le (by
    rw [pi, dg]; refine gP_mono st fun t => ?_
    split_ifs with h
    · rw [fh_one]; norm_num; have := h.2; unfold mOrd at this; norm_num at this ⊢; linarith
    · exact mul_self_nonneg _)
  have p0' : 0 < p 0 := lt_trans (by positivity) p0
  rcases pig p hM1 p0' 32 with ⟨i, hi, k1, k2⟩ | h
  · refine A i hi x1 (le_of_eq ax) L ((le_max_left _ _).trans hL) ε μ e0 (by rw [ax]; exact el) (by rw [ax]; exact hμ) nz hev β M hi hβ hM1 hML hH1 (by rw [← pi, inv_pow]; exact p0.le.trans k1) ?_
    rw [← pi]; refine le_trans ?_ k2
    rw [pi, ds, ds]; exact sn_pr hD (fh_pr (4*i+3)) st
  · have : p 32 ≤ 1 := by
      rw [pi, dg]
      have := gP_mono (L := L) st (h := fun t => fh (4*32) t * fh (4*32) t) (h' := fun _ => 1) fun t => mul_le_one₀ (fh_b _ t).2 (fh_b _ t).1 (fh_b _ t).2
      refine this.trans ?_; rw [gP_one]; unfold ex; rw [mul_one, st.tr]; simp
    have k := mul_lt_mul_of_pos_left p0 (show 0 < (Nn L)^4 by positivity)
    rw [mul_inv_cancel₀ (by positivity), NM] at k; linarith
/-- **Proposition H.15** for the electron model -/
theorem H15F {CT : ℝ} (hCT : 0 ≤ CT) : ∃ K : ℝ, 0 ≤ K ∧ ∃ x1 : ℝ, 0 < x1 ∧ ∃ L1 : ℕ, ∀ ε, 0 < ε → ε ≤ x1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ x1 → ∀ β, Nn L ≤ β → (∀ j, H1at D CT ε μ β (hN L) L j) →
    H24 D.bF (Hmu D L ε μ) β K := by
  obtain ⟨x1, h1, La, A⟩ := lowF hD hCT
  obtain ⟨c, e1, hc, he1, he1', H⟩ := boot1 hD
  obtain ⟨μ1, e2, hμ1, hμ1', h2, h2', Lb, S⟩ := seedF hD (C0 := 7 * c^2 + 8 + CT) (by nlinarith)
  have K4 := KW_nn (7 * c^2 + 8 + CT)
  refine ⟨8 * KW (7 * c^2 + 8 + CT) + 4, by linarith, min (min x1 μ1) (min e1 e2), lt_min (lt_min h1 hμ1) (lt_min he1 h2), max (max La Lb) 4, fun ε e0 el L nz hev hL μ hμ β hβ hH1 => ?_⟩
  have m0 := (min_le_left (min x1 μ1) (min e1 e2)).trans (min_le_left _ _); have m1 := (min_le_left (min x1 μ1) (min e1 e2)).trans (min_le_right _ _)
  have m2 := (min_le_right (min x1 μ1) (min e1 e2)).trans (min_le_left _ _); have m3 := (min_le_right (min x1 μ1) (min e1 e2)).trans (min_le_right _ _)
  have hLa := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have L4 := (le_max_right _ _).trans hL
  have L4r : (4:ℝ) ≤ L := by exact_mod_cast L4
  have N0 := Nn_pos (L := L)
  have β0 := N0.trans_le hβ
  obtain ⟨M, hM1, hML⟩ : ∃ M : ℝ, 1 ≤ M ∧ M^4 = L := by
    refine ⟨Real.sqrt (Real.sqrt L), ?_, ?_⟩
    · rw [Real.one_le_sqrt, Real.one_le_sqrt]; linarith
    · rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have M0 : 0 < M := by linarith
  obtain ⟨Kc, Le⟩ := H ε e0 (el.trans m2) L nz hev L4 μ ((hμ.trans m1).trans hμ1') β hβ
  letI := sysF hD (L := L) ε μ
  have d1 : dG β (Hmu D L ε μ) (1 : FOp L) = 1 := dG_one (L := L) (n := Fock L) β
  have g1 : (fnP (bp D.bF 0) (fun _ => 1) : FOp L) = 1 := fnP_one _
  have N1 : ((Nn L)⁻¹)^4 ≤ 1 := pow_le_one₀ (inv_pos.mpr N0).le (inv_le_one_of_one_le₀ (by unfold Nn; nlinarith))
  obtain ⟨J, W⟩ := wdOf (n := Fock L) (φ := fun _ => 1) (φ' := fun _ => 1) hc hCT L4 hβ M0 hML (Hz_of hD β0 M0 hML hH1) Kc Le
    (show _ ≤ dG β (Hmu D L ε μ) (fnP (bp D.bF 0) fun _ => 1) by rw [g1, d1]; exact N1) (show dG β (Hmu D L ε μ) (fnP (bp D.bF 0) fun _ => 1) ≤ M * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) fun _ => 1) by rw [g1, d1]; linarith)
  rw [gP_one] at W
  refine ⟨A ε e0 (el.trans m0) L nz hev hLa μ (hμ.trans m0) β hβ hH1, ?_, fun u hu hu2 => ?_⟩
  · have a := S ε e0 (el.trans m3) L nz hev hLb β μ M 1 J (hμ.trans m1) W
    rw [d1, mul_one, mul_one] at a
    have e : dG β (Hmu D L ε μ) (bp D.bF 0) = (HI.gib β (Hmu D L ε μ) (Pop D.bF)).re := rfl
    rw [e] at a; unfold mOrd; norm_num at a ⊢; linarith
  · have a : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hmu D L ε μ) (bp D.bF q * 1) ≤ 4 * KW (7 * c^2 + 8 + CT) * Real.sqrt u * dG β (Hmu D L ε μ) 1 := mode_sum W hu hu2
    have b := FH.HX.Pm.card_disk (L := L) hu
    rw [d1, mul_one] at a; simp only [mul_one] at a
    rw [← Real.sqrt_eq_rpow]
    have t : ∀ q : HI.Site L, (HI.gib β (Hmu D L ε μ) ((bp D.bF q)ᴴ * bp D.bF q)).re + (HI.gib β (Hmu D L ε μ) (bp D.bF q * (bp D.bF q)ᴴ)).re ≤ 2 * dG β (Hmu D L ε μ) (bp D.bF q) + 2 / Nn L := fun q => by
      have k : |dG β (Hmu D L ε μ) (bp D.bF q * 1) - dG β (Hmu D L ε μ) ((bp D.bF q)ᴴ * 1)| ≤ 2 / Nn L * dG β (Hmu D L ε μ) 1 := d_diff (β := β) (g := (1 : FOp L)) q
      rw [d1, mul_one, mul_one, mul_one] at k
      have k2 := (abs_le.mp k).1
      have e : dG β (Hmu D L ε μ) (bp D.bF q)ᴴ = (HI.gib β (Hmu D L ε μ) (bp D.bF q * (bp D.bF q)ᴴ)).re := by unfold dG; rw [conjTranspose_conjTranspose]
      have e' : dG β (Hmu D L ε μ) (bp D.bF q) = (HI.gib β (Hmu D L ε μ) ((bp D.bF q)ᴴ * bp D.bF q)).re := rfl
      linarith
    have s := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u) => t q
    rw [Finset.sum_add_distrib (f := fun q => 2 * dG β (Hmu D L ε μ) (bp D.bF q)), ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s
    have c2 : ((Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u).card : ℝ) * (2 / Nn L) ≤ 4 * u^2 := by
      rw [mul_div_assoc', div_le_iff₀ N0]; linarith
    have us : u^2 ≤ Real.sqrt u := by
      refine Real.le_sqrt_of_sq_le ?_; have : u^3 ≤ 1 := pow_le_one₀ hu.le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hu.le]
    have r0 := Real.sqrt_nonneg u
    refine (le_of_eq ?_).trans (s.trans (by linarith))
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : 0 < pinf q ∧ pinf q ≤ u
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
end M
end FH.HX.Pe
#print axioms FH.HX.Pe.one_run
#print axioms FH.HX.Pe.H15F
