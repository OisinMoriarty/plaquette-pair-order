/-
FH.W13L_Cube. Construct each local quotient from the lifted marked and unmarked laws.
(Copy of FH.W13_Cube for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Masked
import FH.C86Z_Trials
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

structure CubeInput (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L)
    (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  md : Jet.Coord (insideJ W P (q.2 i) ∅)
  mn : Jet.Coord fun p : L.Θ × M.Hist => markedJ W P H q i p.1 p.2
  unmarked : Weighted C r Ki W P (q.2 i) e ∅
  marked : ∀ᵐ θ ∂L.π₀, Weighted C r Ki W P (q.2 i) e (L.marks θ)

include hM st in
theorem build_cube {δ s : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hL : Ok5 mG agree c.κ δ L)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (h : CubeInput C r Ki W P H q i e) :
    ∃ T : LocalData α (growth C) r c ok U Ki (q.2 i) e (liftA s L),
      T.d = insideJ W P (q.2 i) ∅ ∧
      T.N = markedJ W P H q i ∧ Match q i T := by
  have den : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e,
      insideJ W P (q.2 i) ∅ ω vacant = ((Real.exp (U.on (M.cells (q.2 i)) 0 ω ∅).re : ℝ) : ℂ) := by
    refine h.unmarked.mono fun ω hω => ?_
    rw [Load.const hω,Complex.ofReal_exp]
    have hz := FH.R6.on_real st.pot (M.cells (q.2 i)) ω ∅ 0
    simp only [Pi.zero_apply, Complex.ofReal_zero] at hz
    exact congrArg Complex.exp (Complex.ext rfl hz)
  have hd : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e, er (insideJ W P (q.2 i) ∅ ω).nm ≤
      FH.R6.E0 U (q.2 i) ∅ ω * er (growth C * (1+r^3+Ki (q.2 i) ω)^4) := by
    refine h.unmarked.mono fun ω hω => ?_
    simpa only [hM.balg.k0,Nat.cast_zero,add_zero] using hω.er hC hr
  refine ⟨⟨_,_,h.md,h.mn,den,hd,marked_estimate hC hr hL hl hh h.marked⟩,rfl,rfl,?_⟩
  refine ae_of_all _ fun θ => ae_of_all _ fun ω => ?_
  change Jet.zeroProbe (markedJ W P H q i θ ω) = FH.R6.NI U L 0 q i θ ω
  rw [markedJ,map_mul,map_mul,FH.C86Z.proj_inside hw hu,hk,Jet.zeroProbe_base]
  rfl

#print axioms build_cube
end FH.W13.L
