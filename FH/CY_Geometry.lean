/-
One-rate footprints give the geometric inclusions used in the coupled induction.
-/
import FH.CY_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.PB FH.BR FH.R6
open FH.R5 (Ok5 TC TCl)
open FH.R6.CN (ThU StartS)
variable {M : PM} {g R₀ B C₅ : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {L : Label M g} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
local notation "RR" => c.Rj R₀ j

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v

theorem Single.geom : SInv U F RR (2^j) := by
  have md := v.md
  have r := v.R1
  have m := md.bgeo.mono
  refine ⟨m,fun i => (v.st.lab i).1.conn.1,
    fun i h => (R6.CN.El.of md v.hc v.th v.st i h).S,?_,?_⟩
  · intro b i p z hz
    obtain ⟨w,l,k⟩ := Finset.not_disjoint_iff.mp p
    have s := (v.st.pot i).1
    have h : c.ϱ * c.Rj R₀ (U.gen i) ≤ RR := by
      rw [← Rj_succ' v.hc v.th.h1]
      exact Rj_mon v.hc v.th.h1 s
    have t := Rj0 v.hc v.th.h1 (U.gen i)
    have d : M.dist w z ≤ 2*RR :=
      (dist_le_diam l hz).trans ((v.st.pot i).2.1.trans (by nlinarith [v.hc.r.1]))
    exact m _ _ _ (by linarith) (md.gx.col b _ _ w z (by linarith) (by linarith) k d)
  intro b b' p z hz
  obtain ⟨w,l,k⟩ := Finset.not_disjoint_iff.mp p
  have d := (dist_le_diam l hz).trans (md.bgeo.ball _ _ (by linarith))
  exact m _ _ _ (by linarith) (md.gx.col b' _ _ w z (by linarith) (by linarith) k d)

#print axioms Single.geom
end FH.CY
