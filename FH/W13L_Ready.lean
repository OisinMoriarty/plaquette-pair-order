/-
FH.W13L_Ready. Return the H.8 integrability data together with the H.6 masked trial.
(Copy of FH.W13_Ready for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Cube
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

include hM hc th st hok hE
set_option maxHeartbeats 1000000 in
theorem solve_cube {s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hq : TCl L.anchor R q) (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G))
    (hd : CubeInput C R Ki W P H q i (M.ext (q.2 i) ω G)) :
    CubeReady W P H q i (M.ext (q.2 i) ω G) ∧
      LocalTrial q i ω G (growth C) R c ok U Ki (liftA s L) (trialJ W P H q i ω G) := by
  let e := M.ext (q.2 i) ω G
  have hp := FH.R6.CN.plainQ hM hc th (hq i) h ω
  have he : Realized M (q.2 i) e := ⟨ω,G,rfl⟩
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  obtain ⟨T,dt,nt,hmt⟩ := build_cube hM st hC hR hE.o hl hh hw hu hk hd
  obtain ⟨di,_,dn,_⟩ := denom_total hM hc th st (hq i) ha hp he hok
    (growth_nn C) T.md T.const T.hd
  have hL := allowance_el hE hs
  obtain ⟨hi,ho,_⟩ := num_total hM hc th st (hq i) ha hp he hok
    hL.o hL.S hL.r (growth_nn C) T.mn T.hn
  rw [dt] at di dn
  rw [nt] at hi ho
  refine ⟨⟨di,hi,ho,dn⟩,?_⟩
  unfold LocalTrial
  dsimp only
  rw [if_pos ha]
  refine ⟨T,hmt,?_⟩
  unfold trialJ FH.C86Z.ratioJ LocalData.jet
  dsimp only
  rw [if_pos ha,dt,nt,Jet.inv_eq (A:=denJ W P (q.2 i) e) dn]
  rfl

/-- The bound is conditional only on admitted trial data. -/
theorem solve_trial {s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hq : TCl L.anchor R q) (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (hd : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      CubeInput C R Ki W P H q i (M.ext (q.2 i) ω G)) :
    LocalTrial q i ω G (growth C) R c ok U Ki (liftA s L) (trialJ W P H q i ω G) := by
  by_cases ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G)
  · exact (solve_cube hM hc th st hok hE hC hs hl hh hw hu hk hq h ha (hd ha)).2
  · simp [LocalTrial,trialJ,FH.C86Z.ratioJ,ha]

#print axioms solve_cube
#print axioms solve_trial
end FH.W13.L
