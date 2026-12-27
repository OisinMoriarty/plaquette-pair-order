/-
FH.P_All: the fields proved for the definite model `modelP D pref`, collected, and the link of its only free datum `pref` with Part C (`OutP`).
`OutP`: the prefix is the output of Part C (`FH.W.OutC`) AND the exact trace inside that output is the definite trace `ZexP` of a torus (`OutC` alone leaves its `Zex` free, so it says nothing on `D`).
Still free in `OutP`: the path model `P`, the starting family `F₀` (the text: the words of the rotated Hamiltonian, Part A), the charts `rd, im, lift, nb`; R3: `pref` has the argument `m` (FH.P_Model). A definition only; NOT shown satisfiable.
`G_1`, `G_4` are hypotheses in `modelP_cond`. No axioms, no `sorry`.
-/
import FH.P_Tie
import FH.P_Id19
import FH.P_G1
import FH.P_Pin
import FH.P_Hold
import FH.P_MeasG
import FH.W_C17
noncomputable section
namespace FH.P
open FH.HX
/-- the prefix functions `Φ k y` at rate `g` come from Part C, for the definite trace on the torus `d × J` of slope `μ` and centre `ν`; R3: skew field on the axis `hor` (`ZexP` depends on the axis, `cx y` does not) -/
structure OutP (D : HI.Local) (Φ : ℕ → FHG.Fld → FHG.MPot) (lcG : ℕ → Prop) (ε μ ν : ℝ) (d J : ℕ) (g : ℝ) (i : ℕ) (c : FH.C.Cst) (C₅ Cr R₀ : ℝ) (hor : Bool) where
  out : FH.W.OutC Φ lcG g i c C₅ Cr R₀ hor
  exact : ∀ y : FHG.Fld, y.hor = hor → ‖FH.W.cx y‖ ≤ c.ys → out.Zex (FH.W.cx y) = ((ZexP D ε μ ν d J y g : ℝ) : ℂ)
/-- **fields proved without hypothesis** for a good plaquette and any prefix -/
theorem modelP_fields [FHGR.U.Item3] {D : HI.Local} (hD : D.Good) (pref) :
    (modelP D pref).Ok ∧ TieS D (modelP D pref) 0 ∧ FHGR.Id19 (modelP D pref) ∧ FHGR.Trans13 (modelP D pref) ∧ FHG.ExactLink (modelP D pref) ∧
      FHGR.U.MeasG (modelP D pref) ∧ FHGR.U.X.HolZ (modelP D pref) ∧ FHGR.U.CvxT (modelP D pref) :=
  ⟨modelP_Ok hD pref, modelP_TieS D pref, modelP_id19 hD pref, modelP_trans D pref, modelP_ExactLink D pref, measG_X _, holZ_all _, cvxT_all _⟩
/-- **fields proved from G.1 (for this model) and G.4** -/
theorem modelP_cond {D : HI.Local} (hD : D.Good) (pref) (g1 : FHG.G_1 (modelP D pref)) (g4 : FHG.G_4) :
    FHGR.Pbd (modelP D pref) ∧ FHGR.G1per (modelP D pref) := ⟨modelP_pbd hD pref g1 g4, modelP_G1per hD pref g1⟩
end FH.P
#print axioms FH.P.modelP_fields
#print axioms FH.P.modelP_cond
