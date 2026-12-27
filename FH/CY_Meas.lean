/-
Measurability for the chosen field. Only the numerator's auxiliary law needs an almost-everywhere version.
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

theorem Single.inner (l : F.ι) (q : Tr M n) (i : Fin n) :
    ∀ᵐ θ ∂(F.lab l).π, Measurable (NI U (F.lab l) y q i θ) := by
  have p := (v.st.lab l).1
  obtain ⟨gd,t,z,_⟩ := p.gd
  obtain ⟨k,m,h⟩ := z y
  filter_upwards [Gd_ae p t] with θ s
  have a : Measurable fun ω => (F.lab l).f ω ((F.lab l).marks θ.1) θ.1 θ.2 y := by
    simp_rw [h _ s.1 _ s.2]
    exact m.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  unfold NI
  refine ((R6.CN.wum v.md v.st y _).mul a).mul (Finset.measurable_prod _ fun j _ => ?_)
  exact Complex.measurable_ofReal.comp (measurable_const.sub ((Im v.md).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))))

theorem Single.outer (l : F.ι) (q : Tr M n) (i : Fin n) (e : M.Ext) :
    AEStronglyMeasurable (CY.inner U (F.lab l) y q i e) (F.lab l).π := by
  have p := (v.st.lab l).1
  obtain ⟨gd,t,z,_⟩ := p.gd
  obtain ⟨k,m,h⟩ := z y
  have a := (NIm2 v.md v.st.pot p m y i).comp
    ((measurable_const (a:=(q,e))).prodMk (measurable_id (α:=(F.lab l).Θ)))
  refine a.aestronglyMeasurable.congr ((Gd_ae p t).mono fun θ s => ?_)
  change (∫ ω, NIh U (F.lab l) k y q i θ ω ∂M.ker g (q.2 i) ((F.lab l).marks θ.1) e) = _
  unfold CY.inner
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [NIh,NI,h _ s.1 _ s.2])

#print axioms Single.outer
end FH.CY
