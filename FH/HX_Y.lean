/-
FH.HX_Y: the results of the files HX_* in the derivation of FH.Y_All (`FH.T.U.Y.Assumed`): the fields `a1` (Lemma A.1) and `i15` (Lemma I.15) are
proved; the field `h21` (Theorem H.21) follows from H.14, H.15 (for `H_μ` and `H_X`) and H.16.
-/
import FH.Y_All
import FH.HX_A1z

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-- H.14, H.15, H.16 in the form used for H.21; the constant of H.16 does not depend on the window `μs` of slopes, on `ε` or on `L` -/
structure In21 (D : Local) (μ0 : ℝ) : Prop where
  pos : 0 < μ0
  le1 : μ0 ≤ 1
  h14 : ∃ e > 0, H_14 D μ0 e
  h15 : ∀ CT, ∃ K, ∃ e > 0, ∃ L, H_15 D CT K μ0 e L
  h15X : ∃ K L, H_15_pure K L
  h16 : ∀ CT c Cβ, 0 < c → c < Cβ → ∃ CT3, ∀ μs > 0, μs ≤ μ0 → ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ e > 0, ∃ L, H_16 D CT3 μs e c Cβ L

/-- **Theorem H.21**, exactly the field `h21` of `FH.T.U.Y.OnD` -/
theorem h21_field {D : Local} (hD : D.Good) {μ0 : ℝ} (I : In21 D μ0) : ∀ CT c Cβ, 0 < c → c < Cβ → ∃ Ctr, 0 ≤ Ctr ∧ ∀ μs > 0, ∀ ε1 > 0, ∀ L1, H_1 D CT μs ε1 c Cβ L1 → ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3 := by
  intro CT c Cβ hc hcβ
  obtain ⟨CT3, h16⟩ := I.h16 CT c Cβ hc hcβ
  obtain ⟨C19, b1, h19⟩ := H_19_unif hD CT3
  obtain ⟨KX, LX, hp⟩ := I.h15X
  obtain ⟨c2, C20, L20, d1, h20⟩ := H_20_proof hD hp
  obtain ⟨C3, ε3, f1, f2, -, h3⟩ := H_3_proof hD
  obtain ⟨ε18, g1, h18⟩ := H_18_proof hD
  obtain ⟨C18, cm, g2, h18⟩ := h18 (mOrd/8) (by unfold mOrd; norm_num) (C19 / c)
  have h3' : H_3 D (C3 + 1) ε3 := fun ε h0 hl L nz hev hL4 μ hμ => by
    obtain ⟨x1, x2, x3⟩ := h3 ε h0 hl L nz hev hL4 μ hμ
    have hN := Nn_pos (L := L)
    refine ⟨fun σ st => ?_, x2.trans ?_, fun β hβ => (x3 β hβ).trans ?_⟩
    · obtain ⟨y1, y2, y3⟩ := x1 σ st
      have ex0 : 0 ≤ excess (Hmu D L ε μ) σ := sub_nonneg.mpr (ex_ge_gs st _)
      have q : 0 ≤ excess (Hmu D L ε μ) σ / Nn L := div_nonneg ex0 hN.le
      refine ⟨y1.trans ?_, y2.trans ?_, y3⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by have := abs_nonneg μ; linarith)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) hN.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) hβ.le
  have hc2 := h20.1
  refine ⟨2 * C19 / c + C18 * (1 + C19^2), by positivity, fun μs hμs ε1 hε1 L1 h1 => ?_⟩
  -- a window inside `μ0`
  set m := min μs μ0 with hm
  have m0 : 0 < m := lt_min hμs I.pos
  have h1m : H_1 D CT m ε1 c Cβ L1 := fun ε a b L nz ev hL β hA hB μ hμ => h1 ε a b L nz ev hL β hA hB μ (hμ.trans (min_le_left _ _))
  obtain ⟨e14, p14, h14⟩ := I.h14
  obtain ⟨K, e15, p15, L15, h15⟩ := I.h15 CT
  obtain ⟨e16, p16, L16, h16⟩ := h16 m m0 (min_le_right _ _) ε1 hε1 L1 h1m
  have h14m : H_14 D m e14 := fun δ hδ => by
    obtain ⟨L, h⟩ := h14 δ hδ
    exact ⟨L, fun ε a b L nz ev hL β hA b1 b2 μ hμ => h ε a b L nz ev hL β hA b1 b2 μ (hμ.trans (min_le_right _ _))⟩
  have h15m : H_15 D CT K m e15 L15 := fun ε a b L nz ev hL β hA b1 b2 μ hμ => h15 ε a b L nz ev hL β hA b1 b2 μ (hμ.trans (min_le_right _ _))
  obtain ⟨ε19, L19, b2, h19⟩ := h19 ((min_le_right _ _).trans I.le1) hc hε1 p14 p15 p16 h1m h14m h15m h16
  obtain ⟨L3, h21⟩ := H_21_of D (conserve hD) hc ⟨m0, (min_le_right _ _).trans I.le1⟩ ⟨by linarith, g2, b1, d1⟩ le_rfl h3' h18 h19 h20
  refine ⟨min ε18 (min (ε19/2) (min ε3 (c2 * m^2 / (16 * (C3 + 1))))), lt_min g1 (lt_min (by positivity) (lt_min f2 (by positivity))), L3, fun ε a b L nz ev hL β hA hB => ?_⟩
  obtain ⟨μL, x, y⟩ := h21 ε a b L nz ev hL β hA hB
  exact ⟨μL, x.trans_le (min_le_left _ _), y⟩

open FH.T.U.Y in
/-- `Assumed` of FH.Y_All without `a1` and `i15` -/
theorem Assumed_of (sob : FHE.Sob) (e11 : FHE.E_11) (e12 : FHE.E_12) (e15 : FHE.E_15_3)
    (onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (M : FHG.Model), OnD D rk₀ M) : Assumed :=
  ⟨A1_proof, I_15_proof, sob, e11, e12, e15, onD⟩
open FH.T.U.Y in
/-- **Theorem 0.1** from the list of FH.Y_All without Lemmas A.1 and I.15 -/
theorem Theorem_0_1_of_Y (sob : FHE.Sob) (e11 : FHE.E_11) (e12 : FHE.E_12) (e15 : FHE.E_15_3)
    (onD : ∀ D : Local, D.Good → ∃ (_ : FHGR.U.Item3) (rk₀ : FH.B.RankRule) (M : FHG.Model), OnD D rk₀ M) : FH.A.Theorem_0_1 :=
  Theorem_0_1_of_assumed (Assumed_of sob e11 e12 e15 onD)
end FH.HX
#print axioms FH.HX.h21_field
#print axioms FH.HX.Theorem_0_1_of_Y
