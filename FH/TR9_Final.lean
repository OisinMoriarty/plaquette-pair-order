/-
FH.TR9_Final: Theorem 0.1 from FOUR residual assertions: `trace` follows from `lcb` and `shift` (`FH.TR9.trace_of`), over FH.R12_All.
Conditional: the four fields `lcb`, `rules`, `shift`, `h13` are not proved here. No axioms, no `sorry`.
-/
import FH.R12_All
import FH.TR9_All
noncomputable section
namespace FH.TR9
open FH.R5 (Tl item3)
open FH.R6 (prefB CstB6)
open FHGR.U.X FHGR.U.W FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X FH.P FH.PA FH.R8
open FH.T (pull XF)
open FH.PB (sbas_exists)

structure AssertionsT [FHGR.U.Item3] (D : Local) (rk₀ : FH.B.RankRule) (b : SBas D) (cst : CstF) : Prop where
  lcb : ∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t
  rules : FH.O87.StateRules (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))
  shift : ∃ t, FH.CY.GT.NeedShift D b cst t
  h13 : FH.HX.Pe.H13x (pull (FH.W.rkF rk₀)) D (modelP D (prefB D b cst)) FH.HY.prof

structure AssumedT : Prop where
  onD : ∀ (Cf : ℝ → ℝ) (D : Local) (hD : D.Good), ∃ T : Tl, T.Ok ∧ ∃ cst : CstF,
    @AssertionsT (item3 (bounded T)) D (FH.K.rkK FH.b₀) (sbas_exists hD).some cst ∧
    ∃ t, @CstB6 (item3 (bounded T)) Cf D cst t ∧ @FH.CN.CstLC (item3 (bounded T)) D cst t

theorem Theorem_0_1_of_assumedT (a : AssumedT) : FH.A.Theorem_0_1 := by
  obtain ⟨C₀, h0⟩ := trace_of
  refine FH.R12.Theorem_0_1_of_assumed12 ⟨fun Cf D hD => ?_⟩
  obtain ⟨T, hT, cst, h, t, h1, h2⟩ := a.onD (fun x => max (max (Cf x) (C₀ x)) (FH.R6.CN.C40 x)) D hD
  letI := item3 (bounded T)
  have k0 : CstB6 C₀ D cst t := FH.HY.CstB6.mono h1 (fun _ => (le_max_right _ _).trans (le_max_left _ _))
  have k1 : CstB6 Cf D cst t := FH.HY.CstB6.mono h1 (fun _ => (le_max_left _ _).trans (le_max_left _ _))
  have k2 : CstB6 FH.R6.CN.C40 D cst t := FH.HY.CstB6.mono h1 (fun _ => le_max_right _ _)
  obtain ⟨t3, h3⟩ := FH.CT.cht hD (sbas_exists hD).some cst
  obtain ⟨t4, h4⟩ := (FH.CN.lcb_iff_c12 hD k2 h3).mpr h.lcb
  obtain ⟨t5, h5⟩ := h.shift
  exact ⟨T, hT, cst, ⟨h.lcb, h0 hD k0 h2 h4 h5, h.rules, h.shift, h.h13⟩, t, k1, h2⟩
/-- `trace_of` in exactly the field type of `Assertions12` -/
theorem trace_field : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {rk₀ : FH.B.RankRule} {b : SBas D} {cst : CstF} {t : Fix3 → Thr}, CstB6 Cf D cst t → FH.CN.CstLC D cst t →
    (∃ t, FH.CN.C12Bridge D b cst (pull (FH.W.rkF rk₀)) t) → (∃ t, FH.CY.GT.NeedShift D b cst t) → FHGR.U.TraceB (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) := by
  obtain ⟨C₀, h0⟩ := trace_of
  refine ⟨fun x => max (C₀ x) (FH.R6.CN.C40 x), fun {_ D} hD {rk₀ b cst t} h1 h2 hl ⟨t5, h5⟩ => ?_⟩
  obtain ⟨t3, h3⟩ := FH.CT.cht hD b cst
  obtain ⟨t4, h4⟩ := (FH.CN.lcb_iff_c12 hD (FH.HY.CstB6.mono h1 fun _ => le_max_right _ _) h3).mpr hl
  exact h0 hD (FH.HY.CstB6.mono h1 fun _ => le_max_left _ _) h2 h4 h5
#print axioms trace_field
#print axioms Theorem_0_1_of_assumedT
end FH.TR9
