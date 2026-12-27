/-
FH.W13L_Ratio. The full normalized local H.6 quotient with its denominator identity.
(Copy of FH.W13_Ratio for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Num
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
  {a : M.Pt} {Q : M.Cb} (hQ : TC M a (c.Rj R₀ j) Q)
  {e : M.Ext} (ha : M.adm g Q e) (hp : M.plain Q e) (he : Realized M Q e)
local notation "R" => c.Rj R₀ j
variable {L : Label M g} (hok : OkC ok) (hL : Ok5 mG agree c.κ (c.del R₀ j) L)
  (hS : L.S ⊆ M.B a (c.Rj R₀ j / 20)) (hr : ∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ c.Rj R₀ j / c.K)
def capRatio (c : Cst) (B r : ℝ) := 5 * (max 1 (price c B r))^5

theorem cap_nn (c : Cst) (B r : ℝ) : 0 ≤ capRatio c B r := by
  unfold capRatio; positivity

/-- This includes both measures and the order of integration from C.5. -/
def nj (Q : M.Cb) (e : M.Ext) (L : Label M g) (N : L.Θ → M.Hist → Jet α) :=
  intJ L.π fun θ => intJ (M.ker g Q (L.marks θ.1) e) (N θ)

def dj (g : ℝ) (Q : M.Cb) (e : M.Ext) (d : M.Hist → Jet α) :=
  intJ (M.ker g Q ∅ e) d

/-- Integrand hypotheses for a single admitted exterior. -/
structure LocalData (α : Type) [Fintype α] [Wt α] (B r : ℝ) (c : Cst)
    (ok : Finset M.Cell → ML M → Prop) (U : Pot M) (Ki : M.Cb → M.Hist → ℕ)
    (Q : M.Cb) (e : M.Ext) (L : Label M g) where
  d : M.Hist → Jet α
  N : L.Θ → M.Hist → Jet α
  md : Jet.Coord d
  mn : Jet.Coord fun p : L.Θ × M.Hist => N p.1 p.2
  const : ∀ᵐ ω ∂M.ker g Q ∅ e, d ω vacant = ((Real.exp (U.on (M.cells Q) 0 ω ∅).re : ℝ) : ℂ)
  hd : ∀ᵐ ω ∂M.ker g Q ∅ e, er (d ω).nm ≤
      FH.R6.E0 U Q ∅ ω * er (B * (1 + r^3 + Ki Q ω)^4)
  hn : ∀ᵐ θ ∂L.π₀, MarkedBound B r c ok U Ki Q e L θ (fun s => N (θ,s))

def LocalData.jet {r : ℝ} (T : LocalData α B r c ok U Ki Q e L) :=
  nj Q e L T.N * Jet.recip (dj g Q e T.d)

include hM hc th st hQ ha hp he hok hL hS hr in
set_option maxHeartbeats 800000 in
theorem ratio_total (hb : 0 ≤ B) (T : LocalData α B R c ok U Ki Q e L) :
    let D := dj g Q e T.d
    let N := nj Q e L T.N
    D vacant ≠ 0 ∧ D * T.jet = N ∧
    D vacant = ((FH.R6.D0 g U Q e).toReal : ℂ) ∧
    T.jet.nm ≤ capRatio c B R * L.book c.c₀ := by
  obtain ⟨_,eq,hD,md⟩ := denom_total hM hc th st hQ ha hp he hok hb T.md T.const T.hd
  obtain ⟨_,_,mn⟩ := num_total hM hc th st hQ ha hp he hok hL hS hr hb T.mn T.hn
  have hA : 0 ≤ L.book c.c₀ := mul_nonneg hL.A0 (Real.exp_pos _).le
  let b := max 1 (price c B R)
  have h : price c B R ≤ b := le_max_right _ _
  have hd : (dj g Q e T.d).nm ≤ b * ‖dj g Q e T.d vacant‖ :=
    md.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hn : (nj Q e L T.N).nm ≤ L.book c.c₀ * b * ‖dj g Q e T.d vacant‖ := by
    rw [dj,eq,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA)
      ENNReal.toReal_nonneg)
  refine ⟨hD,(Jet.solved hD).2 rfl,eq,
    (Jet.nquotient_bound hA (le_max_left _ _) hD hd hn).trans_eq ?_⟩
  unfold capRatio; ring

#print axioms ratio_total
end FH.W13.L
