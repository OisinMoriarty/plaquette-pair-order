/-
FH.W13L_List. Absolute control before the last trial integral, also for the dummy.
(Copy of FH.W13_List for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Ready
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

/-- All the geometric and measurable inputs still needed at a label.
The inner conclusion is required only off the exclusion and on acceptance. -/
structure LabelInput (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L) : Prop where
  coord : ∀ ω G, ¬ M.has (M.B L.anchor (4*r)) G →
    Jet.Coord (triesJ W P H ω G (n := M.nT 0 r))
  lists : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ i ω G,
    ¬ M.has (M.B L.anchor (4*r)) G → M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      CubeInput C r Ki W P H q i (M.ext (q.2 i) ω G)

/-- The terminal output covers the integrated correction, its total
integrability and the individual trials which occur again in the dummy. -/
structure LabelOutput (r b s : ℝ) (D : ℕ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L) : Prop where
  ready : TrialReady W P H r
  bound : ∀ ω G, (correctionJ W P H r ω G).nm ≤ r^D * (liftA s L).book b
  absolute : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ ω G,
    ¬ M.has (M.B L.anchor (4*r)) G →
    ∑ i, (trialJ W P H q i ω G).nm ≤ r^D * (liftA s L).book b

include hM hc th st hok hE
set_option maxHeartbeats 1000000 in
theorem list_bound {s : ℝ} {D : ℕ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hB : absorb c (growth C) ≤ R₀) (hD : 67 ≤ D)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hi : LabelInput C R Ki W P H) :
    ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ListReady W P H R q ∧
      ∀ ω G, ¬ M.has (M.B L.anchor (4*R)) G →
      ∑ i, (trialJ W P H q i ω G).nm ≤ R^D * (liftA s L).book c.c₀ := by
  have hr := FH.R6.Rj_ge0 hc th.h1 j
  have ht := (FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)).2
  have hE' := allowance_el hE hs
  have b : 0 ≤ (liftA s L).book c.c₀ := mul_nonneg hh.1 (Real.exp_pos _).le
  have hn := hM.geo.nT 0 _ hr
  filter_upwards [ht,hi.lists] with q hq hiq
  refine ⟨fun i ω G he ha =>
    (solve_cube hM hc th st hok hE hC hs hl hh hw hu hk hq he ha (hiq i ω G he ha)).1, ?_⟩
  intro ω G he
  let p := capRatio c (growth C) R
  have hp : 0 ≤ p := cap_nn _ _ _
  have each (i : Fin (M.nT 0 R)) :
      (trialJ W P H q i ω G).nm ≤ p * (liftA s L).book c.c₀ := by
    have h := solve_trial hM hc th st hok hE hC hs hl hh hw hu hk hq he (hiq i ω G he)
    unfold LocalTrial at h
    dsimp only at h
    split_ifs at h with ha
    · obtain ⟨T,hm,eq⟩ := h
      rw [eq]
      exact (ratio_at_trial hM hc th st hok hE' (growth_nn C) hq he ha T hm).2
    · rw [h,Jet.nm_zero]; exact mul_nonneg hp b
  refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn hp).trans
    (cap_power c (growth_nn C) (th.h1.trans hr) (hB.trans hr) hD)) b

#print axioms list_bound
end FH.W13.L
