/-
The existing one-rate stage estimates give the support, probability and
admission facts needed for the first response. In particular they give
nonvanishing of the actual Dint, with the exterior realized by ω and G.
-/
import FH.C86P_Markers
import FH.CY_TSide

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube
open Classical
variable {M : PM} {U : Pot M} {F : C.Fam M 0} {L : Label M 0}

def AdmittedDen (R : ℝ) (U : Pot M) (L : Label M 0) : Prop :=
  ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ∀ ω G, ¬M.has (M.B L.anchor (4*R)) G →
    ∀ i, M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Dint (g := 0) U 0 (q.2 i) (M.ext (q.2 i) ω G) ≠ 0

structure Standard (U : Pot M) (F : C.Fam M 0) (R : ℝ) (W : ℕ) : Prop where
  contained : ∀ i, Contained (F.lab i)
  prob : ∀ i, IsProbabilityMeasure (F.lab i).π₀
  deep : ∀ i, Elig W (F.lab i) → CY.DrTrial R (F.lab i)
  den : ∀ i, Elig W (F.lab i) → AdmittedDen R U (F.lab i)

variable {R₀ B C₅ : ℝ} {j : ℕ} {D : CY.Domain M} {c : Cst}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}

theorem standard (v : CY.Single D B mG Ki ok agree c C₅ R₀ j 0 U F) :
    Standard U F (c.Rj R₀ j) (2^j) := by
  have h := v.drSide
  refine ⟨fun i => (h.props i).inside, fun i => (h.props i).prob, h.trial, ?_⟩
  intro a ha
  have e := R6.CN.El.of v.md v.hc v.th v.st a ha
  unfold AdmittedDen
  filter_upwards [(v.side.trial (F.lab a).anchor).2] with q hq
  intro ω G ho i hi
  exact (R6.CN.NDle v.md v.hc v.th v.hk v.st e.o e.S e.r e.k (hq i) hi
    (R6.CN.plainQ v.md v.hc v.th (hq i) ho ω) ⟨ω,G,rfl⟩ v.y1).1

/-- Only stages strictly below m are used. -/
def Regular (c : Cst) (R₀ : ℝ) (F₀ : C.Fam M 0) (m : ℕ) : Prop :=
  ∀ j < m, Standard (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2 (c.Rj R₀ j) (2^j)

#print axioms standard
end FH.C86P.Cube

