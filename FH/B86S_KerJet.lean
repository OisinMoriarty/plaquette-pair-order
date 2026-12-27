/-
FH.B86S_KerJet. Input (K) of the clock recursion for the actual model: `KerClock` for the probed inner weight, when the
event coordinates S are carried by a set I of times.
-/
import FH.B86S_Kernel
import FH.B86T_ClockAll
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86S
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.W13.Slot
open FH.C86Z FH.C86Z.Physical FH.B86D FH.B86T
local notation "er" => ENNReal.ofReal

section path
variable {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type*} [Fintype ι]

/-- the event coordinates S -/
def evs (S : Finset E) : Finset (Coord T X E) := S.map ⟨Sum.inr,Sum.inr_injective⟩

theorem leg_event (S : Finset E) (a : ℂ) (g : E → ℂ) :
    leg (evs (T := T) (X := X) S) (eventJ a g (0 : Coord T X E → ℂ)) = 4 * ∑ e ∈ S, ‖g e‖ₑ := by
  have h : ∀ (s : Fin 4) (e : E), (eventJ a g (0 : Coord T X E → ℂ)) (leg1 s (.inr e)) = g e := by
    intro s e
    rw [eventJ, Jet.add_cf, Jet.base_cf, if_neg (leg1_ne _ _), zero_add]
    exact (linear_leg (eventOnly g) vacant s rfl (.inr e)).trans (if_pos rfl)
  unfold leg evs
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem ze_event (a : ℂ) (g : E → ℂ) : B86D.ze (eventJ a g (0 : Coord T X E → ℂ)) = ‖a‖ₑ := by
  unfold B86D.ze; congr 1; exact zero_event a g

theorem leg_exposure (S : Finset E) (f : T → X → ℂ) :
    leg (evs S) (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) = 0 := by
  have : ∀ (s : Fin 4) (e : E), (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) (leg1 s (.inr e)) = 0 := by
    intro s e
    rw [C86Z.weight, Jet.base_mul, exp_one_cf]
    have : (linear (exposure f)) (leg1 s (.inr e) : Slot (Coord T X E)) = 0 :=
      (linear_leg (exposure f) vacant s rfl (.inr e)).trans (if_pos rfl)
    rw [this, mul_zero, mul_zero]
  unfold leg evs
  simp [this]

theorem ze_exposure (f : T → X → ℂ) : B86D.ze (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) = 1 := by
  have h : Jet.zeroProbe (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) = 1 := by rw [zero_weight]; simp
  unfold B86D.ze
  rw [show (C86Z.weight (exposure f) (0 : Coord T X E → ℂ)) vacant = _ from h]; simp

/-- **the clock of one conditional path**: one event has its probe in S -/
theorem leg_path (S : Finset E) (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) (g : ι → E → ℂ) :
    leg (evs S) (pathJ z f a g (0 : Coord T X E → ℂ)) ≤
      ‖z‖ₑ * ∑ i, (4 * ∑ e ∈ S, ‖g i e‖ₑ) * ∏ l ∈ Finset.univ.erase i, ‖a l‖ₑ := by
  unfold pathJ
  rw [leg_base_mul]
  refine mul_le_mul_left' (leg_mul.trans ?_) _
  rw [leg_exposure, zero_mul, add_zero, ze_exposure, one_mul]
  refine (leg_prod _ _).trans (le_of_eq ?_)
  simp only [leg_event, ze_event]
end path

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

/-- the event coordinates S are carried by the times I -/
structure Carried (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] {E : Type} (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (S : Finset E) (I : Set ℝ) : Prop where
  meas : MeasurableSet I
  ord : ∀ e ∈ S, ∀ u, u ∉ I → ∀ a, ρ u a e = 0
  vert : ∀ e ∈ S, ∀ u, u ∉ I → ∀ v, τ u v e = 0

theorem sum_enorm (S : Finset E) (g : E → ℂ) {B : ℝ} (h : ∑ e, ‖g e‖ ≤ B) : ∑ e ∈ S, ‖g e‖ₑ ≤ er B := by
  calc _ = er (∑ e ∈ S, ‖g e‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        exact Finset.sum_congr rfl fun e _ => (ofReal_norm_eq_enorm _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans h)

variable {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ} {S : Finset E} {I : Set ℝ}

theorem inside_leg (hp : Interface.Probes b ε hor d J r ρ τ B) (hI : Carried b ε hor d ρ τ S I) (Q : CbB d J) (γ : HB d J) :
    leg (evs S) ((inside P hor d J r ρ 0).wi Q γ) ≤ er (4*B) * cnt Q.1 J I γ.1 := by
  have b0 : 0 ≤ B := zero_le_one.trans hp.one
  refine (leg_path S 1 _ _ _).trans ?_
  unfold cnt
  rw [enorm_one, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Finset.prod_const_one, mul_one]
  have four : er (4*B) = 4 * er B := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  unfold ordinary
  by_cases h : inA Q.1 J (γ.1.2 i,γ.1.1.2.2 i)
  · simp only [if_pos h]
    cases ha : γ.1.1.2.2 i with
    | inr v => simp
    | inl a =>
      by_cases ht : γ.1.2 i ∈ I
      · rw [if_pos ⟨by rw [ha] at h; exact h,rfl,ht⟩, mul_one, four]
        exact mul_le_mul_left' (sum_enorm S _ (hp.ord _ _)) _
      · have : ∑ e ∈ S, ‖ρ (γ.1.2 i) (.inl a) e‖ₑ = 0 := Finset.sum_eq_zero fun e he => by rw [hI.ord e he _ ht]; simp
        simp only [this, mul_zero]; exact zero_le _
  · simp [if_neg h]

/-- constant of the clock of the kernel -/
def kerCK (P : Params) (B : ℝ) : ℝ := 8*cC3 P + 4*B

/-- **input (K)** -/
theorem ker_clock (hD : D.Good) (hτ : 0 ≤ P.τ) {κ R CK : ℝ} (hR : 1 ≤ R) (hC : kerCK P B ≤ CK)
    (hp : Interface.Probes b ε hor d J r ρ τ B) (hI : Carried b ε hor d ρ τ S I) :
    KerClock (M := pmC d J P hor) (Spn (famC (F0B b ε P hor d J κ 0))) (inside P hor d J r ρ 0) (evs S) (volume I) CK R := by
  intro a Q hQ e _ _ _ G oG dG
  have b0 : 0 ≤ B := zero_le_one.trans hp.one
  have bG : BalB (d := d) (J := J) G := by
    rcases oG with rfl | h
    · exact ⟨fun z hz => absurd hz (Finset.notMem_empty z), by simp⟩
    · exact spn_bal hD b ε P hor κ 0 _ G h
  have s1 : R ≤ Q.1.s := hQ.s1
  have s2 : Q.1.s ≤ 2*R := hQ.s2
  have p6 : (0:ℝ) < Q.1.s / 6 := by linarith
  have h := crude_clock (P := P) hτ hor Q bG (fun z hz => lt_of_lt_of_le p6 (dG z hz).2) e hI.meas
  refine (lintegral_mono fun ω => inside_leg hp hI Q ω).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' h _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_right' ?_ _
  change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have c0 : 0 ≤ cC3 P := by unfold cC3; positivity
  have r3 : 1 ≤ R^3 := one_le_pow₀ hR
  have s3 : Q.1.s^3 ≤ 8*R^3 := by
    calc _ ≤ (2*R)^3 := pow_le_pow_left₀ (by linarith) s2 3
      _ = _ := by ring
  have e1 : 4*B ≤ Real.exp (4*B*R^3) := by
    have := Real.add_one_le_exp (4*B*R^3)
    nlinarith
  calc _ ≤ Real.exp (4*B*R^3) * Real.exp (8*cC3 P*R^3) :=
        mul_le_mul e1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (kerCK P B * R^3) := by rw [← Real.exp_add]; congr 1; unfold kerCK; ring
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC (by linarith))

#print axioms leg_path
#print axioms ker_clock
end FH.B86S
