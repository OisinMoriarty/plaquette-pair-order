/-
FH.W13L_Trial. The masked trial average at the physical scale and its zero-order identity.
(Copy of FH.W13_Trial for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Expect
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
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F)
  {L : Label M g} {n : ℕ} {q : Tr M n} {i : Fin n} {e : M.Ext}
local notation "R" => c.Rj R₀ j

def LocalTrial (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M)
    (B r : ℝ) (c : Cst) (ok : Finset M.Cell → ML M → Prop) (U : Pot M)
    (Ki : M.Cb → M.Hist → ℕ) (L : Label M g) (Y : Jet α) : Prop :=
  let e := M.ext (q.2 i) ω G
  if M.adm g (q.2 i) e then
    ∃ T : LocalData α B r c ok U Ki (q.2 i) e L, Match q i T ∧ Y = T.jet
  else Y = 0

def value (L : Label M g) (r : ℝ) (G : ML M)
    (X : Tr M (M.nT g r) → Fin (M.nT g r) → Jet α) : Jet α :=
  if M.has (M.B L.anchor (4*r)) G then 0
  else intJ (M.trLaw L.anchor r (M.nT g r)) fun q => ∑ i, X q i

variable (hok : OkC ok) (hE : El mG ok agree c R₀ j L)
include hM hc th st hok hE

theorem sum_at_trial (hb : 0 ≤ B) (hq : TCl L.anchor R q)
    {ω : M.Hist} {G : ML M} (h : ¬ M.has (M.B L.anchor (4*R)) G)
    {X : Fin n → Jet α} (hn : (n : ℝ) ≤ 2*R^6)
    (hX : ∀ i, LocalTrial q i ω G B R c ok U Ki L (X i)) :
    (∑ i, X i) vacant = ∑ i, GAi U L 0 q i ω G ∧
      (∑ i, X i).nm ≤ 2*R^6 * (capRatio c B R * L.book c.c₀) := by
  have hA : 0 ≤ L.book c.c₀ := mul_nonneg hE.o.A0 (Real.exp_pos _).le
  have ht := mul_nonneg (cap_nn c B R) hA
  refine Jet.trial_sum ht (fun i => ?_) (by simpa using hn)
  have xi := hX i
  unfold LocalTrial at xi
  dsimp only at xi
  split_ifs at xi with ha
  · obtain ⟨T,hne,eq⟩ := xi
    rw [eq]
    exact ratio_at_trial hM hc th st hok hE hb hq h ha T hne
  · rw [xi, Jet.nm_zero, GAi]
    rw [if_neg ha]
    exact ⟨rfl,ht⟩

set_option maxHeartbeats 800000 in
/-- A single mask test outside a trial expectation. Inside, all the earlier
failures still act on the marked history. No ratio is used on a rejected cube. -/
theorem trial_total {D : ℕ} (hb : 0 ≤ B) (hB : absorb c B ≤ R₀) (hD : 67 ≤ D)
    {ω : M.Hist} {G : ML M} {X : Tr M (M.nT g R) → Fin (M.nT g R) → Jet α}
    (data : ¬ M.has (M.B L.anchor (4*R)) G →
      Jet.Coord (fun q => ∑ i, X q i) ∧
      ∀ᵐ q ∂M.trLaw L.anchor R (M.nT g R), ∀ i, LocalTrial q i ω G B R c ok U Ki L (X q i)) :
    value L R G X vacant = GA U L R 0 ω G ∧
    (value L R G X).nm ≤ R^D * L.book c.c₀ := by
  have hA : 0 ≤ L.book c.c₀ := mul_nonneg hE.o.A0 (Real.exp_pos _).le
  have hr := Rj_ge0 hc th.h1 j
  have h1 := th.h1.trans hr
  have hR : 0 ≤ R := zero_le_one.trans h1
  have nn := mul_nonneg (pow_nonneg hR D) hA
  unfold value GA excl
  split_ifs with hh
  · exact ⟨rfl,by rw [Jet.nm_zero]; exact nn⟩
  obtain ⟨m,h⟩ := data hh
  haveI := (tr_ok hM hc th st L.anchor (M.nT g R)).1
  have hq := (tr_ok hM hc th st L.anchor (M.nT g R)).2
  have b := (hq.and h).mono fun q hq' =>
    sum_at_trial hM hc th st hok hE hb hq'.1 hh (hM.geo.nT g _ hr) hq'.2
  refine ⟨integral_congr_ae (b.mono fun q bq => bq.1), (Jet.expect m nn ?_).2⟩
  refine b.mono fun q bq => bq.2.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap_power c hb h1 (hB.trans hr) hD) hA

#print axioms trial_total
end FH.W13.L
