/-
H.8(a). Isolate the actual analytic hypotheses for a probed step.
No denominator or side assertion is part of these integrability clauses.
The existing unprobed CY.Single gives both when the jet projects to it.
-/
import FH.C86Z_Induction
import FH.CY_TSide

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.C FH.CY FH.W13
open FH.R5 (TC TCl)

variable {M : PM} {F : Fam M 0} {U : Pot M} {L : Label M 0} {α : Type} [Fintype α]
  {R R₀ B C₅ : ℝ} {n j : ℕ} {y : Fld} {D : Domain M} {c : Cst}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
  {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {H : FamJ α F}

structure Moments (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L)
    (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  den : IntJ (M.ker 0 (q.2 i) ∅ e) (insideJ W P (q.2 i) ∅)
  inner : ∀ᵐ θ : L.Θ ∂L.π,
    IntJ (M.ker 0 (q.2 i) (L.marks θ.1) e) (markedJ W P K q i θ)
  outer : IntJ L.π (innerNumJ W P K q i e)

structure TrialMoments (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L) (R : ℝ) : Prop where
  lists : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), TCl L.anchor R q →
    ∀ i ω G, ¬ M.has (M.B L.anchor (4 * R)) G →
    M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) → Moments W P K q i (M.ext (q.2 i) ω G)
  trials : ∀ ω G, ¬ M.has (M.B L.anchor (4 * R)) G →
    IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P K ω G)

def StepMoments (W : InnerJ α M) (P : PotJ α U) (H : FamJ α F) (R : ℝ) (b : ℕ) : Prop :=
  ∀ a, Elig b (F.lab a) → TrialMoments W P (H.lab a) R

def PrefixMoments (W : InnerJ α M) (c : Cst) (R₀ : ℝ) (H : FamJ α F) (k : ℕ) : Prop :=
  ∀ j < k, StepMoments W (stageJ W c R₀ H j).pot (stageJ W c R₀ H j).fam
    (c.Rj R₀ j) (2 ^ j)

variable (v : Single D B mG Ki ok agree c C₅ R₀ j y U F)
include v

theorem den_scalar {a Q}
    (t : TC M a (c.Rj R₀ j) Q) (ω : M.Hist) (G : ML M)
    (off : ¬ M.has (M.B a (4 * c.Rj R₀ j)) G) (ha : M.adm 0 Q (M.ext Q ω G)) :
    Dint (g := 0) U y Q (M.ext Q ω G) ≠ 0 := by
  have plain := FH.R6.CN.plainQ v.md v.hc v.th t off ω
  have real : FH.R6.CN.Realized M Q (M.ext Q ω G) := ⟨ω,G,rfl⟩
  have h := FH.R6.CN.D_ratio v.md v.hc v.th v.st t ha plain real v.hk v.y1
  intro hz
  rw [hz, zero_div, zero_sub, norm_neg, norm_one] at h
  norm_num at h

theorem den_ne (hw : W.Proj y) (hu : P.Proj y) {a Q}
    (t : TC M a (c.Rj R₀ j) Q) (ω : M.Hist) (G : ML M)
    (off : ¬ M.has (M.B a (4 * c.Rj R₀ j)) G) (ha : M.adm 0 Q (M.ext Q ω G)) :
    Jet.zeroProbe (denJ W P Q (M.ext Q ω G)) ≠ 0 := by
  rw [proj_den hw hu]
  exact den_scalar v t ω G off ha

theorem moments_trial (hw : W.Proj y) (hu : P.Proj y)
    (h : TrialMoments W P K (c.Rj R₀ j)) : TrialReady W P K (c.Rj R₀ j) := by
  refine ⟨?_,h.trials⟩
  filter_upwards [(v.side.trial L.anchor).2, h.lists] with q t hq
  intro i ω G off ad
  have m := hq t i ω G off ad
  exact ⟨m.den, m.inner, m.outer, den_ne v hw hu (t i) ω G off ad⟩

#print axioms den_scalar
#print axioms den_ne
#print axioms moments_trial
end FH.C86Z
