/-
FH.HY_All: summary of HY_*. `partH_prefB`: the fields `h1`, `h14`, `h15`, `h16` for the definite prefix, from the NAMED statements `CstB6`, `CstLC`, `LCbrS`, `TopBr`, `LCin`, `A11` and `H13x`; the cutoff is the proved `prof`.
`H13x_items`: `H13x` from the item-level statement `ItemsX` (see the warning in FH.HY_H13c).
No axioms, no `sorry`.
-/
import FH.HY_S14
import FH.HY_H13c
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.HR FH.HX FH.HX.Pe FH.T.U FH.T.U.X
set_option linter.all false
noncomputable section
namespace FH.HY
lemma CstB6.mono [FHGR.U.Item3] {Cf Cf' : ℝ → ℝ} {D : Local} {cst : CstF} {t : Fix3 → Thr} (h : CstB6 Cf D cst t) (hc : ∀ x, Cf' x ≤ Cf x) : CstB6 Cf' D cst t := by
  obtain ⟨Cv, v, h⟩ := h
  exact ⟨Cv, v, fun F hF hτ => let ⟨C4, a, b⟩ := h F hF hτ; ⟨C4, (hc _).trans a, b⟩⟩
theorem partH_prefB : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → TopBr D b cst rk t5 → A11 D b → ∀ Clow > 0, LCin rk (FH.P.modelP D (prefB D b cst)) Clow → H13x rk D (FH.P.modelP D (prefB D b cst)) prof →
      H1hypU rk D (FH.P.modelP D (prefB D b cst)) ∧ H14x rk D (FH.P.modelP D (prefB D b cst)) ∧ H15x rk D (FH.P.modelP D (prefB D b cst)) ∧ H16x rk D (FH.P.modelP D (prefB D b cst)) := by
  obtain ⟨C1, H1⟩ := H1p_of
  obtain ⟨C2, H2⟩ := S14x_of
  refine ⟨fun x => max (C1 x) (C2 x), fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 h5 hA Clow hCl hlc h13 => ?_⟩
  exact partH_modelP hD rk _ prof_ok (H1 hD (CstB6.mono h1 fun x => le_max_left _ _) hLC h4 h5 Clow hCl hlc) (H2 hD (CstB6.mono h1 fun x => le_max_right _ _) hLC h4 h5 hA Clow hCl hlc) h13
/-- NAMED, item level: `CovItems` at every admissible point, `C` microscopic (chosen before the exponents), `C_*`, `δ₀` with `C_* δ₀ ≤ 1`, `C_*² δ₀ ≤ 1` -/
def ItemsX [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : Model) (ℓ : ℝ × ℝ → ℝ) : Prop :=
  ∀ c Cβ, 0 < c → c < Cβ → ∃ C ≥ 0, AtAl rk D M (fun L β => BLow L β ∨ BHigh c Cβ L β) fun L _ ε μ β => 0 < β ∧ ∃ Cs δ0 : ℝ, 0 ≤ Cs ∧ 0 ≤ δ0 ∧ Cs * δ0 ≤ 1 ∧ Cs^2 * δ0 ≤ 1 ∧
    ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ f : Link L → HI.Site L → ℝ, (f = (fun e x => (fker ℓ (u^8) p e x).re) ∨ f = fun e x => (fker ℓ (u^8) p e x).im) →
      ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) → CovItems D C Cs δ0 (Nn L * β) L ε μ β f d
lemma Wfld_he {L : ℕ} [NeZero L] (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) : (Wfld f d e).conjTranspose = Wfld f d e := by
  have hn : ∀ x : HI.Site L, Herm (nF x : FOp L) := fun x => nF_hm x
  unfold Wfld
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1; exact two_herm (hn x)
theorem H13x_items [FHGR.U.Item3] {rk : FHG.RankRule} {D : Local} {M : Model} {ℓ : ℝ × ℝ → ℝ} (h : ItemsX rk D M ℓ) : H13x rk D M ℓ := by
  intro c Cβ hc hC
  obtain ⟨C, C0, h⟩ := h c Cβ hc hC
  refine ⟨4 * C + 26, by linarith, fun F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q
  refine ⟨L1, fun ε ok L nz ev hL μ hS β hA hr p u hu f hf d hd => ?_⟩
  obtain ⟨β0, Cs, δ0, a1, a2, a3, a4, k⟩ := h ε ok L nz ev hL μ hS β hA hr
  refine H21_items (k p u hu f hf d hd) β0 a1 a2 a3 a4 le_rfl (Finset.sum_nonneg fun e _ => ?_)
  have := gib_sq (two_herm (Hmu_herm D L ε μ)) β (Wfld f d e)
  rwa [Wfld_he] at this
end FH.HY
#print axioms FH.HY.partH_prefB
#print axioms FH.HY.H13x_items
