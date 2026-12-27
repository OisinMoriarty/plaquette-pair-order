/-
C86Q_TKeep. First responses at the retained histories, general part.
A law and marks of M are restricted to `keep M S`; the fits with the jets, and
the moments `TrialT` at the histories of S, pass to the restricted model.
The way back is `RQ.fibre_carry`.
-/
import FH.RQ_Off
import FH.RQ_Carry
import FH.C86Q_Events

open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.W13 FH.C86Z FH.C86F FH.C86P FH.RiskH.NP.Part
open RQ (resW resP resL resF resS TrialT Pack stages ae_val int_iff)

variable {M : PM} {α : Type} [Fintype α] {S : Set M.Hist} {E' : M.Ext → Prop} {F : C.Fam M 0} {V E : Type}
  {W : InnerJ α M} {R : FamJ α F}

def lawT (S : Set M.Hist) (H : Cube.Law M V E) : Cube.Law (keep M S) V E where
  proxy Q e ω G := H.proxy Q e ω.1 G
  wall Q e := H.wall Q e

def marksT (S : Set M.Hist) (Z : Cube.Marks V E F) : Cube.Marks V E (fam S F) :=
  fun a ω G θ s => Z a ω.1 G θ s

theorem fits_in (hS : MeasurableSet S) {k : Pick α V E} {H : Cube.Law M V E} (h : InputFits k W H) :
    InputFits k (resW S W) (lawT S H) := fun Q e ha G =>
  ae_val (p := fun ω => Fits k (W.wi Q ω) (First.weight 1 (H.proxy Q e ω G))) hS (h Q e ha G)

theorem fits_out {k : Pick α V E} {Z : Cube.Marks V E F} (h : StartFits k R Z) :
    StartFits k (resF S R) (marksT S Z) := fun a ω G θ s => h a ω.1 G θ s

/-- converse of `RQ.moments` -/
theorem moments_back {L : Label M 0} {U : Pot M} {P : PotJ α U} {K : LabelJ α L} (h : Cover M 0 S E') {n : ℕ} {q : Tr M n}
    {i : Fin n} {e : M.Ext} (he : E' e) (m : C86Z.Moments W P K q i e) :
    C86Z.Moments (resW S W) (resP S P) (resL S K) q i e := by
  refine ⟨fun u => ?_,m.inner.mono fun θ hθ u => ?_,?_⟩
  · exact (int_iff h.ms (h.ker_ae he _ _) fun ω => insideJ W P (q.2 i) ∅ ω u).mpr (m.den u)
  · exact (int_iff h.ms (h.ker_ae he _ _) fun ω => markedJ W P K q i θ ω u).mpr (hθ u)
  · have k : innerNumJ (resW S W) (resP S P) (resL S K) q i e = innerNumJ W P K q i e :=
      funext fun θ => RQ.inner h W P K q i e he θ
    exact k ▸ m.outer

theorem trial_back {L : Label M 0} {U : Pot M} {P : PotJ α U} {K : LabelJ α L} (h : Cover M 0 S E') {r : ℝ}
    (m : TrialT S W P K r) : TrialMoments (resW S W) (resP S P) (resL S K) r := by
  refine ⟨m.lists.mono fun q hq t i ω G hG ha => ?_,fun ω G hG => ?_⟩
  · exact moments_back h (h.take _ _ _ ω.2) (hq ((FH.RiskH.NP.Part.tr S).mp t) i ω.1 ω.2 G hG ha)
  · have k : triesJ (resW S W) (resP S P) (resL S K) (n := M.nT 0 r) ω G = triesJ W P K (n := M.nT 0 r) ω.1 G :=
      funext fun q => Finset.sum_congr rfl fun i _ => RQ.trial h W P K q i ω G
    exact k ▸ m.trials ω.1 ω.2 G hG

/-- the moments of all stages below N, at the histories of S -/
def MomT (S : Set M.Hist) (W : InnerJ α M) (c : Cst) (R₀ : ℝ) (R : FamJ α F) (N : ℕ) : Prop :=
  ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ F j).2.lab a) →
    TrialT S W (stageJ W c R₀ R j).pot ((stageJ W c R₀ R j).fam.lab a) (c.Rj R₀ j)

theorem prefix_back (h : Cover M 0 S E') {c : Cst} {R₀ : ℝ} {N : ℕ} (m : MomT S W c R₀ R N) :
    PrefixMoments (resW S W) c R₀ (resF S R) N := by
  intro j hj
  let p : Pack α (keep M S) → Prop := fun x => StepMoments (resW S W) x.2.pot x.2.fam (c.Rj R₀ j) (2^j)
  have k : p (resS S ⟨_,stageJ W c R₀ R j⟩) := fun a ha => trial_back h (m j hj a ha)
  exact (show p ⟨_,_⟩ from (stages h W R c R₀ j) ▸ k)

#print axioms prefix_back
end FH.C86Q.TT
