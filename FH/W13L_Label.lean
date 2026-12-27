/-
FH.W13L_Label. The actual lifted correction satisfies the stage bound and is H.8-ready.
(Copy of FH.W13_Label for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_List
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M 0} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ
  correctionJ newPotJ resJ earlier)
open FH.B86A (liftA)
variable {W : InnerJ α M} {P : PotJ α U} {H : LabelJ α L} {F : Fam M 0}

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
  (hE : FH.R6.CN.El mG ok agree c R₀ j L)
local notation "R" => c.Rj R₀ j
open FH.C86Z (CubeReady ListReady TrialReady StepReady)

theorem LabelOutput.proj {D : ℕ} {s b : ℝ}
    (t : LabelOutput r b s D W P H) (hw : W.Proj 0) (hu : P.Proj 0) (hh : H.Proj 0)
    (ω : M.Hist) (G : ML M) :
    correctionJ W P H r ω G vacant = GA U L r 0 ω G ∧
    (correctionJ W P H r ω G).nm ≤ r^D * (liftA s L).book b :=
  ⟨FH.C86Z.proj_correction hw hu hh r ω G,t.bound ω G⟩

include hM hc th st hok hE
theorem label_total {s : ℝ} {D : ℕ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hB : absorb c (growth C) ≤ R₀) (hD : 67 ≤ D)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hi : LabelInput C R Ki W P H) :
    LabelOutput R c.c₀ s D W P H := by
  have ha := list_bound hM hc th st hok hE hC hs hB hD hl hh hw hu hk hi
  haveI := (FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)).1
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  have b : 0 ≤ R^D * (liftA s L).book c.c₀ :=
    mul_nonneg (pow_nonneg hR _) (mul_nonneg hh.1 (Real.exp_pos _).le)
  have hb (ω : M.Hist) (G : ML M) (he : ¬ M.has (M.B L.anchor (4*R)) G) :
      IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G) ∧
      (intJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G)).nm ≤
        R^D * (liftA s L).book c.c₀ := by
    refine Jet.expect (hi.coord ω G he) b ?_
    exact ha.mono fun _ hq => (Jet.nm_sum _ _).trans (hq.2 ω G he)
  refine ⟨⟨ha.mono fun _ t => t.1,fun ω G he => (hb ω G he).1⟩,?_,ha.mono fun _ t => t.2⟩
  intro ω G
  unfold correctionJ FH.C86Z.excludeJ
  split_ifs with he
  · rwa [Jet.nm_zero]
  · exact (hb ω G he).2

#print axioms LabelOutput.proj
#print axioms label_total
end FH.W13.L
