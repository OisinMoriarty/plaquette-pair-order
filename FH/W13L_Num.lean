/-
FH.W13L_Num. Integrating over auxiliary marks and trials with the original law.
(Copy of FH.W13_Num for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Marked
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
include hM hc th st hQ ha hp he hok hL hS hr
set_option maxHeartbeats 800000 in
theorem num_total (hb : 0 ≤ B) {N : L.Θ → M.Hist → Jet α}
    (mn : Jet.Coord fun p : L.Θ × M.Hist => N p.1 p.2)
    (hn : ∀ᵐ θ ∂L.π₀, MarkedBound B R c ok U Ki Q e L θ (fun s => N (θ,s))) :
    let K := fun θ : L.Θ => M.ker g Q (L.marks θ.1) e
    let I := fun θ => intJ (K θ) (N θ)
    (∀ᵐ θ ∂L.π, IntJ (K θ) (N θ)) ∧ IntJ L.π I ∧
      (intJ L.π I).nm ≤ L.book c.c₀ * price c B R * (FH.R6.D0 g U Q e).toReal := by
  haveI := hL.prob
  haveI := fun i => (hL.tri i).1
  let K := fun θ : L.Θ => M.ker g Q (L.marks θ.1) e
  have mk : Measurable K :=
    hM.mx.mker.comp (measurable_const.prodMk ((hL.mm.comp measurable_fst).prodMk measurable_const))
  have mf : ∀ θ, IsFiniteMeasure (K θ) := fun _ => hM.mx.kfin _ _ _
  have mi : ∀ θ, Jet.Coord (N θ) :=
    fun θ u => (mn u).comp ((measurable_const (a := θ)).prodMk measurable_id)
  have mo : Jet.Coord fun θ => intJ (K θ) (N θ) :=
    fun u => meas_int mk mf (f := fun θ ω => N θ ω u) (mn u)
  have mm : Measurable fun θ => ∫⁻ ω, er (N θ ω).nm ∂K θ :=
    meas_lint mk mf (f := fun θ ω => er (N θ ω).nm) mn.nm.ennreal_ofReal
  have b : (∫⁻ θ, ∫⁻ ω, er (N θ ω).nm ∂K θ ∂L.π) ≤
      FH.R6.D0 g U Q e * er (price c B R * L.book c.c₀) := by
    unfold Label.π
    rw [lintegral_prod _ mm.aemeasurable]
    refine (lintegral_mono_ae (hn.mono fun θ hθ =>
      marked_inner hM hc th st hQ ha hp he hok hL hS hr hb hθ)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have ht := ENNReal.mul_ne_top (FH.R6.CN.D0top hM hc th st hQ ha hp)
    (ENNReal.ofReal_ne_top (r := price c B R * L.book c.c₀))
  have hi := ae_lt_top mm (ne_top_of_le_ne_top ht b)
  obtain ⟨ho,hb'⟩ := Jet.nbound_two mi mo ht b
  refine ⟨hi.mono fun θ hiθ => (Jet.integrable_of_nm (mi θ) hiθ.ne).2, ho, hb'.trans_eq ?_⟩
  have hA : 0 ≤ L.book c.c₀ := mul_nonneg hL.A0 (Real.exp_pos _).le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (price_nn c _ hb) hA)]
  ring

#print axioms num_total
end FH.W13.L
