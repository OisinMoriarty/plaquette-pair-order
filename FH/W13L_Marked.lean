/-
FH.W13L_Marked. Estimate with all active flags before the trial integral.
(Copy of FH.W13_Marked for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Denom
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

/-- The validity condition is for the full jet. A vanishing scalar
coefficient alone makes no assertion about the derivatives. -/
def MarkedBound (B r : ℝ) (c : Cst) (ok : Finset M.Cell → ML M → Prop)
    (U : Pot M) (Ki : M.Cb → M.Hist → ℕ) (Q : M.Cb) (e : M.Ext)
    (L : Label M g) (θ₀ : L.Θ₀) (N : L.Smp → M.Hist → Jet α) : Prop :=
  ((∃ s ω, N s ω ≠ 0) → ok L.S (L.marks θ₀) ∧ MSep M (L.marks θ₀) L.x L.r) ∧
  ∀ᵐ s ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))),
    ∀ᵐ ω ∂M.ker g Q (L.marks θ₀) e,
      er (N s ω).nm ≤ FH.R6.E0 U Q (L.marks θ₀) ω *
        er (factor B r c.κ (M.kE (L.marks θ₀)) (Ki Q ω) L.A) * er (L.ind ω (L.marks θ₀) s)

include hM hc th st hQ ha hp he hok hL hS hr

set_option maxHeartbeats 800000 in
/-- Numerator with fixed auxiliary marks and all active flags. -/
theorem marked_inner (hb : 0 ≤ B) {θ₀ : L.Θ₀} {N : L.Smp → M.Hist → Jet α}
    (hn : MarkedBound B R c ok U Ki Q e L θ₀ N) :
    ∫⁻ s, ∫⁻ ω, er (N s ω).nm ∂M.ker g Q (L.marks θ₀) e
        ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ≤
      FH.R6.D0 g U Q e * er (price c B R * L.book c.c₀) := by
  haveI := fun i => (hL.tri i).1
  haveI := hM.mx.kfin Q (L.marks θ₀) e
  set G := L.marks θ₀
  have A0 := hL.A0
  by_cases hz : ∃ s ω, N s ω ≠ 0
  swap
  · push_neg at hz
    simp [hz]
  obtain ⟨okg,hm⟩ := hn.1 hz
  have sub : L.S ⊆ M.cells Q := fun z hz => (hQ.deep z (hS hz)).1
  have oG : ok (M.cells Q) G := hok.mono _ _ _ sub okg
  have hR := FH.R6.Rj1 hc th.h1 j
  obtain ⟨ht,ht'⟩ := tilt_range hR
  let Eω : M.Hist → ℝ≥0∞ := fun ω => FH.R6.E0 U Q G ω * er (Real.exp (tilt R * Ki Q ω))
  let K0 := er (toll B R c.κ (M.kE G) L.A)
  have mE : Measurable Eω := (FH.R6.CN.E0m hM st G).mul (Real.measurable_exp.comp ((FH.R6.CN.Km hM).const_mul _)).ennreal_ofReal
  have mi : Measurable fun p : L.Smp × M.Hist => er (L.ind p.2 G p.1) := by
    refine (Finset.measurable_prod _ fun l _ => ?_).ennreal_ofReal
    have m : Measurable fun p : L.Smp × M.Hist => (p.1 l, p.2, G) := ((measurable_pi_apply l).comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
    exact (failm hM _).comp m
  have K0t : K0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have tk : 0 ≤ toll B R c.κ (M.kE G) L.A := by unfold toll; positivity
  have rpos : ∀ i, 0 ≤ L.r i := fun i => by linarith [(hr i).1, hc.pos.2.2.1]
  have fs0 : 0 ≤ ∑ i, L.r i ^ (3 / 2 : ℝ) := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (rpos i) _
  have c14 := FH.R6.CN.C14 hM hc th st hQ ha hp he (x := L.x) (r := L.r) oG (fun z hz => hQ.deep _ (hS (hL.inside θ₀ z hz))) (fun l => ⟨(hr l).1, (hr l).2.trans (div_le_div_of_nonneg_right hQ.s1 (by linarith [hc.K1]))⟩)
    (fun l z hz => hQ.deep _ (hS (hL.res l hz))) hL.dis hm (fun l => (hL.tri l).1) (fun l => fail_int hM _ _ _ (hL.tri l).1 G) ht.le (ht'.trans (by norm_num))
  calc _ ≤ ∫⁻ s, ∫⁻ ω, K0 * (Eω ω * er (L.ind ω G s)) ∂M.ker g Q G e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := by
        refine lintegral_mono_ae (hn.2.mono fun s hs =>
          lintegral_mono_ae (hs.mono fun ω hω => hω.trans ?_))
        have hx := ENNReal.ofReal_le_ofReal
          (factor_le (κ:=c.κ) hb hR (Nat.cast_nonneg (M.kE G)) (Nat.cast_nonneg (Ki Q ω)) A0)
        rw [ENNReal.ofReal_mul tk] at hx
        exact (mul_le_mul_right' (mul_le_mul_left' hx _) _).trans_eq
          (by simp only [K0, Eω]; ring)
    _ = K0 * ∫⁻ s, ∫⁻ ω, Eω ω * er (L.ind ω G s) ∂M.ker g Q G e ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := by
        rw [← lintegral_const_mul' _ _ K0t]; exact lintegral_congr fun s => lintegral_const_mul' _ _ K0t
    _ = K0 * ∫⁻ ω, ∫⁻ s, Eω ω * er (L.ind ω G s) ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∂M.ker g Q G e := by
        rw [lintegral_lintegral_swap ((mE.comp measurable_snd).mul mi).aemeasurable]
    _ = K0 * ∫⁻ ω, FH.R6.E0 U Q G ω * (∏ l, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (L.x l) (L.r l) (M.nT g (L.r l))) * er (Real.exp (tilt R * Ki Q ω)) ∂M.ker g Q G e := by
        congr 1; refine lintegral_congr fun ω => ?_
        have mi' : Measurable fun s : L.Smp => er (L.ind ω G s) := mi.comp (measurable_id.prodMk (measurable_const (a := ω)))
        rw [lintegral_const_mul _ mi', ind_int hM L (fun l => (hL.tri l).1)]
        simp only [Eω]; ring
    _ ≤ K0 * (FH.R6.D0 g U Q e * er (Real.exp ((1 - tilt R) * (c.Ccl * M.kE G - c.ccl * ∑ i, L.r i ^ (3 / 2 : ℝ)) + tilt R * (Csh c * (8 * c.Rj R₀ j ^ 3))))) := mul_le_mul_left' c14 _
    _ ≤ _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul tk]
        exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal
          (tilt_price hc hR (Nat.cast_nonneg (M.kE G)) fs0 A0 hb)) _

#print axioms marked_inner
end FH.W13.L
