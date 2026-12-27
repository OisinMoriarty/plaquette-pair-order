/-
Trial footprints on the actual zero-rate path stay strictly inside their sampling cubes.
-/
import FH.CY_TInduct
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.CN FH.PB FH.BR FH.R6
open FH.R5 (Ok5 TC TCl)
open FH.R6.CN (ThU StartS)
variable {M : PM} {R₀ B C₅ : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M 0} {L : Label M 0} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
local notation "RR" => c.Rj R₀ j

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v


theorem Single.drSide : DrSide F RR (2^j) := by
  refine ⟨fun a => ⟨(v.st.lab a).1.inside,(v.st.lab a).1.prob⟩,?_,?_⟩
  · intro a
    unfold tS
    split_ifs with e
    · exact (v.geom.small a e).trans (v.geom.mono _ _ _ (by linarith [v.R1]))
    exact Finset.Subset.refl _
  intro a e
  unfold DrTrial
  filter_upwards [(v.side.trial (F.lab a).anchor).2] with q hq
  intro i z hz
  exact (show 0 < M.side (q.2 i) / 6 by linarith [(hq i).s1,v.R1]).trans_le
    ((hq i).deep z (v.geom.small a e hz)).2

#print axioms Single.drSide
end FH.CY
