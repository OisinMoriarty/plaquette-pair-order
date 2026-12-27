/-
FH.W13L_Denom. H.6 denominator with flags absent and a cubic-scale interpolation parameter.
(Copy of FH.W13_Denom for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Integral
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

/-- The integrand estimate before discounting the old flags. -/
def factor (b r κ k K A : ℝ) :=
  b * (1+r^3+K+k)^4 * A * Real.exp (-((κ-1/2)*k))

def toll (b r κ k A : ℝ) :=
  b * (8^4 * r^12) * A * Real.exp (k/2 - (κ-1/2)*k)

theorem factor_le {b r κ k K A : ℝ} (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    factor b r κ k K A ≤ toll b r κ k A * Real.exp (tilt r * K) := by
  unfold factor toll
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tilt_polynomial hr hk hK) hb) hA)
      (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_add, sub_eq_add_neg (k/2), Real.exp_add]
  ring

theorem price_nn (c : Cst) (r : ℝ) (hb : 0 ≤ B) : 0 ≤ price c B r := by
  unfold price; positivity

include hM hc th st hQ ha hp he

/-- Denominator. All labels of the partition may be tested at once. -/
theorem denom_integral (hok : OkC ok) (hb : 0 ≤ B)
    {d : M.Hist → Jet α}
    (hd : ∀ᵐ ω ∂M.ker g Q ∅ e, er (d ω).nm ≤
      FH.R6.E0 U Q ∅ ω * er (B * (1 + R^3 + Ki Q ω)^4)) :
    ∫⁻ ω, er (d ω).nm ∂M.ker g Q ∅ e ≤ FH.R6.D0 g U Q e * er (price c B R) := by
  have hr := FH.R6.Rj1 hc th.h1 j
  have ⟨ht,ht'⟩ := tilt_range hr
  have b := FH.R6.CN.C14 hM hc th st hQ ha hp he (nF:=Empty) (x:=Empty.elim)
    (r:=Empty.elim) (G:=∅) (hok.mono _ _ _ (Finset.empty_subset _) hok.empty)
    (by simp) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) ht.le (ht'.trans (by norm_num))
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_empty,
    hM.balg.k0, Nat.cast_zero, mul_zero, sub_zero, zero_add, tilt_cost hr] at b
  let C := B * (8^4 * R^12)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∫⁻ ω, er C * (FH.R6.E0 U Q ∅ ω * er (Real.exp (tilt R * Ki Q ω))) ∂M.ker g Q ∅ e := by
      refine lintegral_mono_ae (hd.mono fun ω hω => hω.trans ?_)
      have f := factor_le (κ:=c.κ) hb hr (k:=0) le_rfl
        (Nat.cast_nonneg (α:=ℝ) (Ki Q ω)) (A:=1) zero_le_one
      simp only [factor, toll, add_zero, mul_one, zero_div, mul_zero, neg_zero, sub_zero,
        Real.exp_zero] at f
      have x := ENNReal.ofReal_le_ofReal f
      rw [ENNReal.ofReal_mul hC] at x
      exact (mul_le_mul_left' x _).trans_eq (mul_left_comm _ _ _)
    _ ≤ er C * (FH.R6.D0 g U Q e * er (Real.exp (4*Csh c))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left' b _
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul hC]
      simp only [price, C, mul_assoc]

/-- The actual unperturbed, positive partition function is the constant term. -/
theorem denom_total (hok : OkC ok) (hb : 0 ≤ B)
    {d : M.Hist → Jet α} (md : Jet.Coord d)
    (const : ∀ᵐ ω ∂M.ker g Q ∅ e, d ω vacant = ((Real.exp (U.on (M.cells Q) 0 ω ∅).re : ℝ) : ℂ))
    (hd : ∀ᵐ ω ∂M.ker g Q ∅ e, er (d ω).nm ≤
      FH.R6.E0 U Q ∅ ω * er (B * (1 + R^3 + Ki Q ω)^4)) :
    let D := intJ (M.ker g Q ∅ e) d
    IntJ (M.ker g Q ∅ e) d ∧ D vacant = ((FH.R6.D0 g U Q e).toReal : ℂ) ∧
    D vacant ≠ 0 ∧ D.nm ≤ price c B R * ‖D vacant‖ := by
  have hD := FH.R6.CN.D0top hM hc th st hQ ha hp
  have ht := ENNReal.mul_ne_top hD (ENNReal.ofReal_ne_top (r := price c B R))
  obtain ⟨hi,hm⟩ := Jet.int_nm md ht (denom_integral hM hc th st hQ ha hp he hok hb hd)
  have eq : (intJ (M.ker g Q ∅ e) d) vacant = ((FH.R6.D0 g U Q e).toReal : ℂ) := by
    unfold intJ
    rw [integral_congr_ae const, integral_complex_ofReal]
    congr 1
    have m : Measurable fun ω => Real.exp (U.on (M.cells Q) 0 ω ∅).re :=
      Real.measurable_exp.comp (Complex.measurable_re.comp
        ((on_meas hM st.pot (M.cells Q) 0).comp (measurable_id.prodMk measurable_const)))
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      m.aestronglyMeasurable
  dsimp only
  have pos := ENNReal.toReal_pos (FH.R6.CN.D0pos hM hc th st hQ ha hp he) hD
  refine ⟨hi,eq,by rw [eq]; exact_mod_cast pos.ne',hm.trans_eq ?_⟩
  rw [eq, Complex.norm_real, Real.norm_of_nonneg pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (price_nn c _ hb), mul_comm]

#print axioms denom_total
end FH.W13.L
