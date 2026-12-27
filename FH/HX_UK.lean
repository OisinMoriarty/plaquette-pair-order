/-
FH.HX_UK: **Lemma G.6 for the definite model** (`G_6_modelP`), and Lemma G.12 from G.5 and the eigenvector step (`G_12_modelP`).
-/
import FH.HX_UJ

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P
open FHG (Fix3 Par Thr HC tor)

variable {D : Local} (hD : D.Good) (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot)
local notation "MD" => modelP D pref
local notation "pI" => FHG.pinf (modelP D pref)

section aux
variable {L : ℕ} [NeZero L]
lemma nS_B : nS L * bp (bS L) 0 = bp (bS L) 0 * nS L - bp (bS L) 0 := by
  rw [nS_diag]; ext s s'; rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  by_cases h : bp (bS L) 0 s s' = 0
  · rw [h]; simp
  · have : (occ s' : ℂ) = occ s + 1 := by
      unfold bp at h; rw [Matrix.smul_apply, Matrix.sum_apply] at h
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      rw [Matrix.smul_apply] at hx; exact_mod_cast bS_occ (right_ne_zero_of_mul hx)
    push_cast; rw [this]; ring
include hD in
lemma Q_B : Qop L * bp D.bF 0 = bp D.bF 0 * Qop L - (bp D.bF 0 : FOp L) := by
  have := congrArg conjTranspose (Qbp hD (L := L) 0); unfold HI.brk at this
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, show (Qop L)ᴴ = Qop L from Qop_herm L] at this
  rw [sub_eq_iff_eq_add] at this; rw [this]; abel
/-- the pins are `N (B + B†)` -/
lemma pins_B (φ : Vec (Fock L)) : (HI.ev φ (Pm.pins D : FOp L)).re = Nn L * (2 * (HI.ev φ (bp D.bF 0 : FOp L)).re) := by
  have hN := Nn_pos (L := L)
  have : (HI.ev φ (∑ x, (D.bF x : FOp L))).re = Nn L * (HI.ev φ (bp D.bF 0 : FOp L)).re := by
    rw [bp0, ev_smul, show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  unfold Pm.pins; rw [Finset.sum_add_distrib, ← conjTranspose_sum, ev_add, Complex.add_re, ev_st, this]; ring
end aux

include hD in
/-- Lemma G.1 with a pin -/
lemma G1g : ∃ eG > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ eG → ∀ μ g, |μ| ≤ 1 → 0 ≤ g → g ≤ 1 → ∀ L L' : ℕ, Even L → 4 ≤ L → Even L' → 4 ≤ L' →
    |(layP D ε (tor L)).pr0 μ 0 g - (layP D ε (tor L')).pr0 μ 0 g| ≤ C * ((L:ℝ)⁻¹ + (L':ℝ)⁻¹) := by
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G_1_modelP hD (fun _ _ _ _ _ _ _ => fun _ _ _ => 0)
  have l0 := lgL_nn; have g0 := g_ps hD
  refine ⟨eG, heG, lgL + 3 * CG, by positivity, fun ε e0 e1 μ g hμ h0 h1 L L' ev hL ev' hL' => ?_⟩
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have L4' : (4:ℝ) ≤ L' := by exact_mod_cast hL'
  have a : |(layP D ε (tor L)).pr L μ 0 g - (layP D ε (tor L')).pr L' μ 0 g| ≤ CG * (2 * (L:ℝ)⁻¹ + 2 * (L':ℝ)⁻¹ + (L:ℝ)⁻¹ + (L':ℝ)⁻¹) := by
    have := (hG ε e0 e1).1 μ 0 g hμ h0 h1 (by rw [abs_zero]; show 0 ≤ D.g / (64 * ε^2); positivity) (tor L) (tor L') (tor_ok ev hL) (tor_ok ev' hL') L L' (by linarith) (by linarith)
    have i : ∀ L : ℕ, (tor L).inv = 2 * (L:ℝ)⁻¹ := fun L => by unfold FHG.Shape.inv FHG.tor; ring
    rw [i, i] at this; exact this
  have b := pr_pr0' (D := D) ε (tor L) (N_pos (tor_ok ev hL)) μ 0 g (show (0:ℝ) < L by linarith)
  have b' := pr_pr0' (D := D) ε (tor L') (N_pos (tor_ok ev' hL')) μ 0 g (show (0:ℝ) < L' by linarith)
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2, b'.1, b'.2]

set_option maxHeartbeats 2000000 in
include hD in
/-- **pins on small sides**: the vector of the pure model on the successful space -/
theorem pinS : ∃ V > 0, V ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ μ, |μ| ≤ V → ∃ L : ℕ, Even L ∧ 4 ≤ L ∧ (L:ℝ)⁻¹ ≤ ε ∧ ∀ g, 0 ≤ g → g ≤ 1 →
    pI ε μ + c * g - C * ε ≤ (layP D ε (tor L)).pr0 μ 0 g := by
  obtain ⟨μ1, m1, m2, CV, hCV, L1, H⟩ := H16p
  obtain ⟨C3, e3, hC3, he3, -, h3⟩ := H_3_proof hD
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1z hD pref
  obtain ⟨Ct, hCt, et, het, ht⟩ := lft_en hD
  obtain ⟨C5, c5, h5⟩ := dblQ hD 1 (𝒢 := ∅) Set.finite_empty (fun g h => absurd h (Set.notMem_empty g)) 1
  set m0 : ℝ := mOrd / 8 with hm0
  have m0p : 0 < m0 := by rw [hm0]; unfold mOrd; norm_num
  refine ⟨μ1, m1, m2, Real.sqrt m0, Real.sqrt_pos.mpr m0p, C3 + CG + Ct + (10 + (C5 + 10) / (2 * m0)), by positivity, min (min e3 eG) (min et 1), by positivity, fun ε e0 e1 μ hμ => ?_⟩
  have ε3 : ε ≤ e3 := e1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have εG : ε ≤ eG := e1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have εt : ε ≤ et := e1.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨n0, hn0⟩ := exists_nat_ge (1/ε)
  obtain ⟨L, hL, hev⟩ : ∃ L, L = 2 * (L1 + n0 + 2) ∧ Even L := ⟨_, rfl, even_two_mul _⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n+1 := ⟨L-1, by omega⟩
  have L4 : 4 ≤ n+1 := by omega
  have Lr : (4:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast L4
  have Le : 1/ε ≤ ((n+1:ℕ):ℝ) := hn0.trans (by exact_mod_cast (by omega : n0 ≤ n+1))
  have Li : ((n+1:ℕ):ℝ)⁻¹ ≤ ε := by rw [inv_le_comm₀ (by linarith) e0, ← one_div]; exact Le
  have hN := Nn_pos (L := n+1)
  have NL : ((n+1:ℕ):ℝ) ≤ Nn (n+1) := by unfold Nn; nlinarith
  have Ni : (Nn (n+1))⁻¹ ≤ ε := (inv_anti₀ (by linarith) NL).trans Li
  have μ1' : |μ| ≤ 1 := hμ.trans m2
  refine ⟨n+1, hev, L4, Li, fun g h0 h1 => ?_⟩
  obtain ⟨hh, -, hvv⟩ := H (n+1) inferInstance hev (by omega) (Nn (n+1)) μ hμ le_rfl
  obtain ⟨ψ, En, y, b1, b2, b3, b4, b5, b6⟩ := h46p (V := CV + 1) (by linarith) (show 2 ≤ Nn (n+1) by linarith) hN (h24_lo hh) (hvv.trans (by linarith))
  rw [mul_div_assoc, div_self hN.ne', mul_one] at b5
  -- the double commutator
  have I := inst hD (L := n+1)
  have ib : InN D 1 ∅ 1 (bp D.bF 0 : FOp (n+1)) := by have := InN.sum (D := D) (C0 := 1) (𝒢 := ∅) (L := n+1) InN.one I.b; rwa [mul_one] at this
  have ibs : InN D 1 ∅ 1 (bp D.bF 0 : FOp (n+1))ᴴ := by have := InN.sum (D := D) (C0 := 1) (𝒢 := ∅) (L := n+1) InN.one I.bs; rwa [mul_one] at this
  have iB := itw_B hD (L := n+1)
  have iK : Itw D (Exch D.bF - (μ:ℂ) • Qop (n+1) : FOp (n+1)) (Hm (n+1) μ) := by
    unfold Hm; rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]; exact (itw_K hD).add ((itw_Q hD).smul _)
  have isub : ∀ {T T' : FOp (n+1)} {τ τ' : SOp (n+1)}, Itw D T τ → Itw D T' τ' → Itw D (T - T') (τ - τ') := fun h h' => by
    have := h.add (h'.smul (-1)); rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have ibr : ∀ {T T' : FOp (n+1)} {τ τ' : SOp (n+1)}, Itw D T τ → Itw D T' τ' → Itw D (HI.brk T T') (HI.brk τ τ') := fun h h' => isub (h.mul h') (h'.mul h)
  have ls : ∀ a b : Vec (Spin (n+1)), lft D a - lft D b = lft D (a - b) := fun a b => by
    have := lft_smul (D := D) (-1) b; rw [neg_one_smul, neg_one_smul] at this
    rw [sub_eq_add_neg, ← this, ← lft_add, ← sub_eq_add_neg]
  have lin : ∀ v w : Vec (Spin (n+1)), (Inner.inner ℂ (lft D v) (lft D w) : ℂ) = Inner.inner ℂ v w := fun v w => by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    simp only [← lft_smul, ls, ← lft_add, lft_norm hD]
  have iev : ∀ {T : FOp (n+1)} {τ : SOp (n+1)}, Itw D T τ → ∀ w, HI.ev (lft D w) T = HI.ev w τ := fun h w => by unfold HI.ev; rw [h, lin]
  have n1 : ‖lft D ψ‖ = 1 := by rw [lft_norm hD, b1]
  have dc : (HI.ev ψ (HI.brk (bp (bS (n+1)) 0)ᴴ (HI.brk (Hm (n+1) μ) (bp (bS (n+1)) 0)))).re ≤ C5 := by
    rw [← iev (ibr iB.2 (ibr iK iB.1))]
    refine (le_abs_self _).trans ((re_ev_le _ _).trans ?_)
    rw [n1, one_pow, mul_one]
    refine (h5 (n+1) inferInstance μ μ1' _ _ ⟨1, le_rfl, ibs⟩ ⟨1, le_rfl, ib⟩).trans ?_
    exact div_le_self c5 (N1 L4)
  have oB : opN (bp (bS (n+1)) 0) ≤ 1 := opN_le zero_le_one fun w => by
    rw [← lft_norm hD (act _ w), ← iB.1, ← lft_norm hD w]; exact (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (I.le _ I.b) (norm_nonneg _))
  obtain ⟨φ, f1, f2, f3⟩ := pinGain (Hm_h μ) nS_he nS_B oB b1 b2 b3 m0p b6 c5 dc
  -- the trial vector
  have t1 := ht ε e0 εt (n+1) inferInstance hev L4 μ φ f1
  have nφ : ‖lft D φ‖ = 1 := by rw [lft_norm hD, f1]
  have t2 := gs_le (Hmu D (n+1) ε μ - (g:ℂ) • (Pm.pins D : FOp (n+1))) (lft D φ) nφ
  rw [ev_sub', ev_smul, Complex.sub_re, Complex.re_ofReal_mul, pins_B, iev iB.1] at t2
  have gq : gs (Hm (n+1) μ) = eX (n+1) μ := rfl
  rw [gq] at f2 b5
  have q1 : (C5 + (En - eX (n+1) μ)) / (2 * m0) ≤ (C5 + 10) / (2 * m0) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have q2 : g * (Nn (n+1) * Real.sqrt m0) ≤ g * (Nn (n+1) * (2 * (HI.ev φ (bp (bS (n+1)) 0)).re)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f3 hN.le) h0
  have tot : gs (Hmu D (n+1) ε μ - (g:ℂ) • (Pm.pins D : FOp (n+1))) ≤ eX (n+1) μ + (10 + (C5 + 10) / (2 * m0)) + Ct * ε * Nn (n+1) - g * (Nn (n+1) * Real.sqrt m0) := by linarith
  have a := (hG ε e0 εG μ μ1' (n+1) hev L4).1
  have b := (h3 ε e0 ε3 (n+1) inferInstance hev L4 μ μ1').2.1
  rw [pr0_tor ε μ 0 n L4, Complex.ofReal_zero, zero_smul, sub_zero] at a
  rw [pr0_tor ε μ g n L4]
  have i0 := (inv_pos.mpr hN).le
  have tot' := mul_le_mul_of_nonneg_right tot i0
  have b' := mul_le_mul_of_nonneg_right (abs_le.mp b).1 i0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 10 + (C5 + 10) / (2 * m0) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ] at tot' ⊢
  have ni : Nn (n+1) * (Nn (n+1))⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
  have r1 : (eX (n+1) μ + Z + Ct * ε * Nn (n+1) - g * (Nn (n+1) * Real.sqrt m0)) * (Nn (n+1))⁻¹ = eX (n+1) μ * (Nn (n+1))⁻¹ + Z * (Nn (n+1))⁻¹ + Ct * ε - g * Real.sqrt m0 := by
    linear_combination (Ct * ε - g * Real.sqrt m0) * ni
  have r2 : -(C3 * ε * Nn (n+1)) * (Nn (n+1))⁻¹ = -(C3 * ε) := by linear_combination (-(C3 * ε)) * ni
  rw [r1] at tot'; rw [r2, sub_mul] at b'
  have r3 : Z * (Nn (n+1))⁻¹ ≤ Z * ε := mul_le_mul_of_nonneg_left Ni Z0
  have r4 := mul_le_mul_of_nonneg_left Li hCG.le
  rw [div_eq_mul_inv] at a ⊢
  have a1 := (abs_le.mp a).1
  have b'' := (abs_le.mp b).2
  have b2' := mul_le_mul_of_nonneg_right b'' i0
  have r5 : C3 * ε * Nn (n+1) * (Nn (n+1))⁻¹ = C3 * ε := by linear_combination (C3 * ε) * ni
  rw [r5, sub_mul] at b2'
  linarith

set_option maxHeartbeats 2000000 in
include hD in
/-- **pins on large sides**: the vector of (H46) at the anchor -/
theorem pinL (C mo : ℝ) (hC : 0 < C) (hmo : 0 < mo) : ∃ c > 0, ∃ K > 0, ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ μ, |μ| ≤ 1 → ∀ L : ℕ, Even L → 4 ≤ L → ∀ β : ℝ, (L:ℝ)^2 ≤ β →
    FHG.H46 (layP D ε (tor L)) μ β C mo true → ∀ g, 0 ≤ g → pI ε μ + c * g - K * (L:ℝ)⁻¹ ≤ (layP D ε (tor L)).pr0 μ 0 g := by
  obtain ⟨C3, e3, hC3, he3, -, h3⟩ := H_3_proof hD
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1z hD pref
  obtain ⟨e5, he5, h5'⟩ := H_5_proof hD
  obtain ⟨C5, h5⟩ := h5' 1 ∅ 1 Set.finite_empty (fun g h => absurd h (Set.notMem_empty g))
  set δ : ℝ := |C5| * (1 + C3 * (1 + C)) with hδ
  have δ0 : 0 ≤ δ := by positivity
  have m0p : 0 < mo/8 := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = C + (δ + C) / (2 * (mo/8)) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  refine ⟨Real.sqrt (mo/8), Real.sqrt_pos.mpr m0p, CG + Z, by linarith, min (min e3 eG) (min e5 1), by positivity, fun ε e0 e1 μ hμ L hev L4 β hβ h46 g h0 => ?_⟩
  have ε3 : ε ≤ e3 := e1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have εG : ε ≤ eG := e1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ε5 : ε ≤ e5 := e1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have εo : ε ≤ 1 := e1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n, rfl⟩ : ∃ n, L = n+1 := ⟨L-1, by omega⟩
  have Lr : (4:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast L4
  have hN := Nn_pos (L := n+1)
  have NL : ((n+1:ℕ):ℝ) ≤ Nn (n+1) := by unfold Nn; nlinarith
  have Ni : (Nn (n+1))⁻¹ ≤ ((n+1:ℕ):ℝ)⁻¹ := inv_anti₀ (by linarith) NL
  have Nβ : Nn (n+1) ≤ β := hβ
  have eN : (tor (n+1)).N = Nn (n+1) := by unfold FHG.Shape.N Nn FHG.tor; push_cast; ring
  obtain ⟨ψr, En, k, p1, p2, p3, -, -, p5, p6⟩ := h46
  haveI : Nonempty (layP D ε (tor (n+1))).ι := ⟨(fun _ _ => false : (tor (n+1)).V → Loc)⟩
  have K0 : cx ((layP D ε (tor (n+1))).K μ 0 0) = Hmu D (n+1) ε μ := (cx_tor ε μ 0 n L4).trans (by rw [Complex.ofReal_zero, zero_smul, sub_zero])
  have Qc : cx (layP D ε (tor (n+1))).Q = Qop (n+1) := (cx_rpt QS_RM).trans (QS_tor (n+1))
  have Bc : cx (layP D ε (tor (n+1))).B = (bp D.bF 0 : FOp (n+1)) := by
    unfold FHG.Layer.B; rw [cx_smul, cx_sum, eN, bp0]; push_cast; congr 1
    exact Finset.sum_congr rfl fun x _ => cx_rpt (bF_RM D x)
  have Pc : cx (layP D ε (tor (n+1))).P = (bp D.bF 0 : FOp (n+1))ᴴ * bp D.bF 0 := by unfold FHG.Layer.P; rw [cx_mul, cx_T, Bc]
  let ψ : Vec (Fock (n+1)) := cv ψr
  have b1 : ‖ψ‖ = 1 := by have := norm_cv ψr; rw [p1] at this; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have cs : ∀ c : ℝ, cv (c • ψr) = (c:ℂ) • ψ := fun c => by ext i; show ((c * ψr i : ℝ):ℂ) = (c:ℂ) * (ψr i : ℂ); push_cast; rfl
  have b2 : act (Hmu D (n+1) ε μ) ψ = (En:ℂ) • ψ := by rw [← K0]; exact (act_cv _ _).trans (by rw [p2]; exact cs En)
  have b3 : act (Qop (n+1)) ψ = (k:ℂ) • ψ := by rw [← Qc]; exact (act_cv _ _).trans (by rw [p3]; exact cs k)
  have b6 : mo/8 ≤ (HI.ev ψ ((bp D.bF 0 : FOp (n+1))ᴴ * bp D.bF 0)).re := by
    rw [← Pc]; have := ev_cv (layP D ε (tor (n+1))).P ψr
    rw [show HI.ev ψ (cx (layP D ε (tor (n+1))).P) = _ from this, Complex.ofReal_re]; exact p6
  have mg : FHG.minE ((layP D ε (tor (n+1))).K μ 0 0) = gs (Hmu D (n+1) ε μ) := by rw [minE_gs (K_sym ε _ μ 0 0)]; exact congrArg gs K0
  have b5 : En - gs (Hmu D (n+1) ε μ) ≤ C := by
    rw [mg, eN] at p5; refine p5.trans ?_
    rw [div_le_iff₀ (by linarith)]; exact mul_le_mul_of_nonneg_left Nβ hC.le
  have evE : (HI.ev ψ (Hmu D (n+1) ε μ)).re = En := by unfold HI.ev; rw [b2, inner_smul_right, inner_self_eq_norm_sq_to_K, b1]; simp
  have st := vst_state b1
  have fl := ((h3 ε e0 ε3 (n+1) inferInstance hev L4 μ hμ).1 _ st).1
  have ex0 : excess (Hmu D (n+1) ε μ) (vst ψ) ≤ C := by unfold excess; rw [ex_vstv, evE]; exact b5
  have fl' : failD D (vst ψ) / ε ≤ C3 * (1 + C) := by
    rw [div_le_iff₀ e0]; refine fl.trans ?_
    have x1 : excess (Hmu D (n+1) ε μ) (vst ψ) / Nn (n+1) ≤ C := by rw [div_le_iff₀ hN]; have := N1 L4; nlinarith
    have x2 : C3 * ε^2 * (ε + excess (Hmu D (n+1) ε μ) (vst ψ) / Nn (n+1)) ≤ C3 * ε^2 * (1 + C) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have x3 : C3 * (1 + C) * ε^2 ≤ C3 * (1 + C) * ε := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have I := inst hD (L := n+1)
  have ib : InN D 1 ∅ 1 (bp D.bF 0 : FOp (n+1)) := by have := InN.sum (D := D) (C0 := 1) (𝒢 := ∅) (L := n+1) InN.one I.b; rwa [mul_one] at this
  have ibs : InN D 1 ∅ 1 (bp D.bF 0 : FOp (n+1))ᴴ := by have := InN.sum (D := D) (C0 := 1) (𝒢 := ∅) (L := n+1) InN.one I.bs; rwa [mul_one] at this
  have dc : (HI.ev ψ (HI.brk (bp D.bF 0 : FOp (n+1))ᴴ (HI.brk (Hmu D (n+1) ε μ) (bp D.bF 0)))).re ≤ δ := by
    have z := h5 ε e0 ε5 (n+1) inferInstance hev L4 μ hμ _ st _ _ ⟨1, le_rfl, ibs⟩ ⟨1, le_rfl, ib⟩
    rw [ex_vstv] at z
    refine (Complex.re_le_norm _).trans (z.trans ?_)
    have f0 : 0 ≤ failD D (vst ψ) := mul_nonneg (inv_pos.mpr hN).le (Finset.sum_nonneg fun x _ => q_nn hD st x)
    have y1 : 0 ≤ 1 + failD D (vst ψ) / ε := by positivity
    have y2 : C5 / Nn (n+1) ≤ |C5| := by rw [div_le_iff₀ hN]; have := N1 L4; nlinarith [le_abs_self C5, abs_nonneg C5]
    exact (mul_le_mul_of_nonneg_right y2 y1).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  obtain ⟨φ, f1, f2, f3⟩ := pinGain (Hmu_herm D (n+1) ε μ) (Qop_herm (n+1)) (Q_B hD) (I.le _ I.b) b1 b2 b3 m0p b6 δ0 dc
  have t2 := gs_le (Hmu D (n+1) ε μ - (g:ℂ) • (Pm.pins D : FOp (n+1))) φ f1
  rw [ev_sub', ev_smul, Complex.sub_re, Complex.re_ofReal_mul, pins_B] at t2
  have q1 : (δ + (En - gs (Hmu D (n+1) ε μ))) / (2 * (mo/8)) ≤ (δ + C) / (2 * (mo/8)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have q2 : g * (Nn (n+1) * Real.sqrt (mo/8)) ≤ g * (Nn (n+1) * (2 * (HI.ev φ (bp D.bF 0 : FOp (n+1))).re)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f3 hN.le) h0
  have tot : gs (Hmu D (n+1) ε μ - (g:ℂ) • (Pm.pins D : FOp (n+1))) ≤ gs (Hmu D (n+1) ε μ) + Z - g * (Nn (n+1) * Real.sqrt (mo/8)) := by rw [hZ]; linarith
  have a := (hG ε e0 εG μ hμ (n+1) hev L4).1
  rw [pr0_tor ε μ 0 n L4, Complex.ofReal_zero, zero_smul, sub_zero] at a
  rw [pr0_tor ε μ g n L4]
  have i0 := (inv_pos.mpr hN).le
  have tot' := mul_le_mul_of_nonneg_right tot i0
  have r1 : (gs (Hmu D (n+1) ε μ) + Z - g * (Nn (n+1) * Real.sqrt (mo/8))) * (Nn (n+1))⁻¹ = gs (Hmu D (n+1) ε μ) * (Nn (n+1))⁻¹ + Z * (Nn (n+1))⁻¹ - g * Real.sqrt (mo/8) := by
    have : Nn (n+1) * (Nn (n+1))⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
    linear_combination (- g * Real.sqrt (mo/8)) * this
  rw [r1] at tot'
  have r3 : Z * (Nn (n+1))⁻¹ ≤ Z * ((n+1:ℕ):ℝ)⁻¹ := mul_le_mul_of_nonneg_left Ni Z0
  rw [div_eq_mul_inv] at a; rw [div_eq_mul_inv (gs _)]
  have a1 := (abs_le.mp a).1
  rw [add_mul CG]; linarith

/-- the doubled pressure with a pin -/
lemma Pd_g (hD : D.Good) {q : Par} {μ m g : ℝ} {n J : ℕ} (hJ : 0 < J) :
    FHG.Pd (modelP D pref) q μ m (n+1) J FHG.Fld.zero g = 2 * D.τ * (layP D q.ε (tor (n+1))).pr (D.τ * J) μ 0 g := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have V0 : 0 < FHG.tvol (n+1) J := by unfold FHG.tvol; positivity
  have τ0 := hD.τpos
  have l := log_ZexP D q.ε μ (2*m) (n+1) J { v := 0 } g rfl (z1_pos D q.ε μ (FHG.tor (n+1)) 0 0 g (D.τ * J) true).ne'
  have a : FHG.Pd (modelP D pref) q μ m (n+1) J FHG.Fld.zero g = Real.log (ZexP D q.ε μ (2*m) (n+1) J { v := 0 } g) / FHG.tvol (n+1) J := rfl
  have t := layP_trE D q.ε μ 0 g (D.τ * J) (tor (n+1)); rw [zero_div, add_zero] at t
  have : (layP D q.ε (tor (n+1))).pr (D.τ * J) μ 0 g = Real.log (z1 D q.ε μ (FHG.tor (n+1)) { v := 0 } g (D.τ * J)) / (D.τ * J * ((n+1:ℕ):ℝ)^2) := by
    show Real.log (FHG.trE (D.τ * J) ((layP D q.ε (FHG.tor (n+1))).K μ 0 g)) / (D.τ * J * (((n+1:ℕ):ℝ) * ((n+1:ℕ):ℝ))) = _
    rw [t, pow_two]
  rw [a, l, this]; unfold FHG.tvol; field_simp; ring

include hD in
/-- a crude lower bound: pins cost at most `2g` for each site -/
lemma pr0_crude {ε μ g : ℝ} {n : ℕ} (h4 : 4 ≤ n+1) (h0 : 0 ≤ g) : (layP D ε (tor (n+1))).pr0 μ 0 0 - 2 * g ≤ (layP D ε (tor (n+1))).pr0 μ 0 g := by
  haveI : Nonempty (Fock (n+1)) := ⟨fun _ _ => false⟩
  have hN := Nn_pos (L := n+1)
  obtain ⟨v, hv, he⟩ := gs_att (Hmu_herm D (n+1) ε μ)
  have t := gs_le (Hmu D (n+1) ε μ - (g:ℂ) • (Pm.pins D : FOp (n+1))) v hv
  rw [ev_sub', ev_smul, Complex.sub_re, Complex.re_ofReal_mul, pins_B, he] at t
  have b := re_ev_le v (bp D.bF 0 : FOp (n+1))
  have I := inst hD (L := n+1)
  rw [hv, one_pow, mul_one] at b
  have b' := (abs_le.mp (b.trans (I.le _ I.b))).1
  have : g * (Nn (n+1) * (2 * (-1))) ≤ g * (Nn (n+1) * (2 * (HI.ev v (bp D.bF 0 : FOp (n+1))).re)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hN.le) h0
  rw [pr0_tor ε μ 0 n h4, pr0_tor ε μ g n h4, Complex.ofReal_zero, zero_smul, sub_zero]
  have e : -(gs (Hmu D (n+1) ε μ) / Nn (n+1)) - 2 * g = -((gs (Hmu D (n+1) ε μ) + 2 * g * Nn (n+1)) / Nn (n+1)) := by field_simp; ring
  rw [e, neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by linarith) hN.le

set_option maxHeartbeats 4000000 in
include hD in
/-- **Lemma G.6 for the definite model** -/
theorem G_6_modelP : FHG.G_6 (modelP D pref) := by
  intro h
  obtain ⟨-, hC, -, hmo⟩ := h.pos
  obtain ⟨V, hV, V1, cs, hcs, Cs, hCs, es, hes, HS⟩ := pinS hD pref
  obtain ⟨cl, hcl, Cl, hCl, el, hel, HL⟩ := pinL hD pref h.C h.mo hC hmo
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G1g hD
  obtain ⟨eZ, heZ, CZ, hCZ, hZ⟩ := G1z hD pref
  have hM := modelP_Ok hD pref
  have τ0 := hD.τpos
  have l0 := lgL_nn
  set τ := D.τ with hτ
  obtain ⟨c, hc⟩ : ∃ c, c = min cs cl := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; positivity
  have ccs : c ≤ cs := by rw [hc]; exact min_le_left _ _
  have ccl : c ≤ cl := by rw [hc]; exact min_le_right _ _
  refine ⟨2*τ*c, by positivity, 2*τ*(Cs + CG), by positivity, fun θ t0 t1 => ⟨2*τ*(lgL/τ + CG + CZ + (Cl + CG)*(2/θ) + (2 + c)*(8/θ)), by positivity, fun F hF hθ hPτ => ?_⟩⟩
  refine ⟨⟨max 2 (2/V), fun _ _ _ _ => 1, min (min es el) (min eG eZ), by positivity⟩, fun q hq L₁ h7 μ m d J R h4 hT hμ hs hA g g0 g1 => ?_⟩
  have e0 := hq.e.1
  have em : q.ε ≤ min (min es el) (min eG eZ) := hq.e.2.2.2
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have dp : (0:ℝ) < d := by linarith
  have J0 : 0 < J := by have := hT.2.2.1; omega
  have Jd : (d:ℝ) ≤ J := by exact_mod_cast hT.2.2.1
  have pp : (FHG.prm (modelP D pref) F q μ m).p = 2 * τ * pI q.ε μ := by show 2 * F.X.P₀.τ * _ = _; rw [hPτ]; rfl
  have mV := mu_small pref hF hV (le_max_right _ _) hq d1 hμ
  have m1 : |μ| ≤ 1 := mV.trans V1
  have er := pr_pr0' (D := D) q.ε (tor d) (N_pos (tor_ok hT.1 h4)) μ 0 g (show 0 < τ * J from mul_pos τ0 (by linarith))
  have er' : lgL * (τ * J)⁻¹ ≤ lgL / τ / d := by
    have : (τ * J)⁻¹ ≤ (τ * d)⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left Jd τ0.le)
    refine (mul_le_mul_of_nonneg_left this l0).trans (le_of_eq (by field_simp))
  have er2 := (abs_le.mp (er.trans er')).1
  have bn := brk_nn hq L₁ d
  have θF : 0 < 2/θ := by positivity
  -- the one-layer bound
  have key : pI q.ε μ + c * g - (lgL/τ + CG + CZ + (Cl + CG)*(2/θ) + (2 + c)*(8/θ)) / d - (Cs + CG) * FHG.brk F q L₁ d ≤ (layP D q.ε (tor d)).pr (τ * J) μ 0 g := by
    have sp : (lgL/τ + CG + CZ + (Cl + CG)*(2/θ) + (2 + c)*(8/θ)) / d = lgL/τ/d + CG/d + CZ/d + (Cl + CG)*(2/θ/d) + (2 + c)*(8/θ/d) := by ring
    have n1 : 0 ≤ CG/d := by positivity
    have n2 : 0 ≤ CZ/d := by positivity
    have n3 : 0 ≤ (Cl + CG)*(2/θ/d) := by positivity
    have n4 : 0 ≤ (2 + c)*(8/θ/d) := by positivity
    rw [sp]
    by_cases hd : (d:ℝ) ≤ FHG.Dst F q L₁
    · have bb : FHG.brk F q L₁ d = q.ε := by unfold FHG.brk; rw [if_pos hd]
      obtain ⟨L, evL, L4, Li, hL⟩ := HS q.ε e0 (em.trans ((min_le_left _ _).trans (min_le_left _ _))) μ mV
      have a := hL g g0 g1
      have b := (abs_le.mp (hG q.ε e0 (em.trans ((min_le_right _ _).trans (min_le_left _ _))) μ g m1 g0 g1 d L hT.1 h4 evL L4)).1
      have cg := mul_le_mul_of_nonneg_right ccs g0
      have li := mul_le_mul_of_nonneg_left Li hCG.le
      rw [bb]; rw [mul_add, ← div_eq_mul_inv] at b; rw [add_mul]; linarith
    · obtain ⟨β, an, ph⟩ := hA.2 (not_le.mp hd)
      have bb : FHG.brk F q L₁ d = 0 := by unfold FHG.brk; rw [if_neg hd]
      rw [bb, mul_zero, sub_zero]
      have lo := an.lo; have hi := an.hi; rw [hθ] at lo hi
      have R0 : (0:ℝ) < R := lt_of_lt_of_le (by positivity) lo
      by_cases R4 : 4 ≤ R
      · have Rd : (R:ℝ) ≤ d := by nlinarith
        have Iμ : FHG.InI MD F q R μ := FHG.InI.mono hF hM hq.e0.1 R0 Rd hμ
        have a := HL q.ε e0 (em.trans ((min_le_left _ _).trans (min_le_right _ _))) μ m1 R an.ev R4 β an.β1.1 (ph.h46 μ Iμ) g g0
        have b := (abs_le.mp (hG q.ε e0 (em.trans ((min_le_right _ _).trans (min_le_left _ _))) μ g m1 g0 g1 d R hT.1 h4 an.ev R4)).1
        have cg := mul_le_mul_of_nonneg_right ccl g0
        have R2 : (R:ℝ)⁻¹ ≤ 2/θ/d := (inv_anti₀ (by positivity) lo).trans (le_of_eq (by field_simp))
        have li := mul_le_mul_of_nonneg_left R2 (show 0 ≤ Cl + CG by positivity)
        rw [mul_add, ← div_eq_mul_inv] at b; rw [add_mul] at li; linarith
      · have R3 : (R:ℝ) ≤ 4 := by exact_mod_cast (by omega : R ≤ 4)
        have big : 1 ≤ 8/θ/d := by rw [le_div_iff₀ dp, one_mul, le_div_iff₀ t0]; linarith
        obtain ⟨n, rfl⟩ : ∃ n, d = n+1 := ⟨d-1, by omega⟩
        have a := pr0_crude (D := D) hD (ε := q.ε) (μ := μ) h4 g0
        have b := (abs_le.mp ((hZ q.ε e0 (em.trans ((min_le_right _ _).trans (min_le_right _ _))) μ m1 (n+1) hT.1 h4).1)).1
        have : (2 + c) * g ≤ (2 + c) * (8/θ/((n+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (g1.trans big) (by linarith)
        rw [← div_eq_mul_inv] at b; linarith
  obtain ⟨n, rfl⟩ : ∃ n, d = n+1 := ⟨d-1, by omega⟩
  rw [Pd_g pref hD J0, pp]
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * τ by positivity)
  refine le_trans (le_of_eq ?_) this
  ring

include hD in
/-- **Lemma G.12 for the definite model**, from G.5 and the eigenvector step -/
theorem G_12_modelP : FHG.G_12 (modelP D pref) := G12_of_s hD.τpos (G_5_modelP hD pref) (Eig12s_proof pref hD)
end FH.HX.U
#print axioms FH.HX.U.G_6_modelP
#print axioms FH.HX.U.G_12_modelP
