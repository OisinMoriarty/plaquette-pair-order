/-
H.8(a). The only unprobed conditions used at a stage are the usual
C.12 side data, almost-sure good trials and the scalar denominator
on admission. These conditions follow from the existing CY.Single.
-/
import FH.C86Z_Moments

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.C FH.CY FH.W13
open FH.R5 (TC TCl)

variable {M : PM} {F : Fam M 0} {U : Pot M} {L : Label M 0} {α : Type} [Fintype α]
  {R R₀ B C₅ : ℝ} {n j b : ℕ} {y : Fld} {D : Domain M} {c : Cst}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
  {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {H : FamJ α F}

def GoodTrials (U : Pot M) (L : Label M 0) (R : ℝ) (y : Fld) : Prop :=
  ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), TCl L.anchor R q ∧
    ∀ i ω G, ¬ M.has (M.B L.anchor (4 * R)) G →
    M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
    Dint (g := 0) U y (q.2 i) (M.ext (q.2 i) ω G) ≠ 0

structure ScalarStep (U : Pot M) (F : Fam M 0) (R : ℝ) (b : ℕ) (y : Fld) : Prop where
  side : DrSide F R b
  trials : ∀ a, Elig b (F.lab a) → GoodTrials U (F.lab a) R y

def ScalarPrefix (F : Fam M 0) (c : Cst) (R₀ : ℝ) (k : ℕ) (y : Fld) : Prop :=
  ∀ j < k, ScalarStep (stage c R₀ F j).1 (stage c R₀ F j).2 (c.Rj R₀ j) (2 ^ j) y

theorem scalar_of_single (v : Single D B mG Ki ok agree c C₅ R₀ j y U F) :
    ScalarStep U F (c.Rj R₀ j) (2 ^ j) y := by
  refine ⟨v.drSide,fun a _ => ?_⟩
  filter_upwards [(v.side.trial (F.lab a).anchor).2] with q t
  exact ⟨t, fun i ω G off ad => den_scalar v (t i) ω G off ad⟩

theorem GoodTrials.ready (g : GoodTrials U L R y) (hw : W.Proj y) (hu : P.Proj y)
    (m : TrialMoments W P K R) : TrialReady W P K R := by
  refine ⟨?_,m.trials⟩
  filter_upwards [g,m.lists] with q h hq
  intro i ω G off ad
  have hm := hq h.1 i ω G off ad
  exact ⟨hm.den, hm.inner, hm.outer, by rw [proj_den hw hu]; exact h.2 _ _ _ off ad⟩

#print axioms scalar_of_single
#print axioms GoodTrials.ready
end FH.C86Z
