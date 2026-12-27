/-
All single-rate estimates follow from the corrected C.10 stage hypotheses and a scalar envelope.
-/
import FH.CY_Budget
import FH.CY_Geometry
import FH.CY_Meas
import FH.CY_Den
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

theorem Single.active (l : F.ι) (e : Elig (2^j) (F.lab l)) :
    Active B RR c.c₀ y U (F.lab l) := by
  have k := R6.CN.El.of v.md v.hc v.th v.st l e
  refine ⟨le_trans ?_ v.cap.m,v.ratio e,v.inner l,v.outer l,?_,?_,?_⟩
  · exact_mod_cast (show (F.lab l).m < 2*2^j from e).le
  · intro ω G n
    exact (R6.CN.GAsum_meas v.md v.hc v.th v.st k y n G).comp
      ((measurable_const (a:=ω)).prodMk measurable_id)
  · intro n q t i ω G b
    refine (R6.CN.GAi_le v.md v.hc v.th v.hk v.st k t i b v.y1).trans ?_
    rw [mul_comm _ B]
    exact mul_le_mul v.cap.large (v.book l).2 (v.book l).1 (le_trans (by norm_num) v.cap.large)
  exact fun _ _ => R6.CN.GA_le v.md v.hc v.th v.hk v.st k v.y1

theorem Single.side : Side D B RR c.c₀ (c.eps R₀ j) (2^j) j y U F := by
  refine ⟨v.geom,(v.md.geo.nT _ _ (Rj_ge0 v.hc v.th.h1 j)).trans v.cap.n,
    fun a => R6.CN.tr_ok v.md v.hc v.th v.st a _,v.basic,v.active,
    v.budget.1,v.budget.2,fun _ => R6.CN.wum v.md v.st y _,v.den,?_,?_,?_⟩
  · exact fun t ω G => (R6.CN.on_le v.md v.hc v.th v.st t v.y0 ω G).trans v.cap.on
  · intro a Q t ω G
    have h := R6.CN.Von v.md v.hc v.th v.hk v.st v.h4 t v.y1 ω G
    exact h.1.trans (h.2.trans v.cap.log)
  exact fun t ω G => R6.CN.res_le v.md v.hc v.th v.hk v.st v.h4 t v.y1 ω G

#print axioms Single.side
end FH.CY
