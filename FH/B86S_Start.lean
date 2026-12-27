/-
FH.B86S_Start. Input (P) of the clock recursion for the actual model: the start clock of the probed primary family.
-/
import FH.B86D_MarkRot
import FH.B86S_KerJet
import FH.B86S_Initial
import FH.B86S_Bit
import FH.W13_StartJ
import FH.RQ_Jets
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86S
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.W13.Slot
open FH.C86Z FH.C86Z.Physical FH.B86D FH.B86T
local notation "er" => ENNReal.ofReal

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B κ : ℝ} {S : Finset E} {I : Set ℝ}

/-- the majorant of the clock of the primary label Z -/
def phi (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (κ B : ℝ) (I : Set ℝ) (Z : Finset (Sl d × Fin J))
    (θ : (Ysy b ε hor d).Ω) : ℝ≥0∞ := GZ b ε P hor d J κ Z * (er (4*B) * marks I (mk1 b ε hor d) θ)

set_option maxHeartbeats 1000000 in
theorem prim_leg (hD : D.Good) (hp : Interface.Probes b ε hor d J r ρ τ B) (hI : Carried b ε hor d ρ τ S I) (hκ : 0 ≤ κ)
    (a : (init b ε P hor d J κ).ι) (γ G θ s) :
    leg (evs S) (((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s) ≤
      phi b ε P hor d J κ B I a.1 θ.1 * er (Real.exp (-((κ-1) * (pmC d J P hor).kE (((init b ε P hor d J κ).lab a).marks θ)))) := by
  have g0 : 0 ≤ D.g := by have t0 := hD.τpos; have as := FH.P.aStar_pos hD; unfold Local.g; positivity
  have b0 : 0 ≤ B := zero_le_one.trans hp.one
  let F := ((init b ε P hor d J κ).lab a).f γ G θ s (turn 1)
  have eq : ((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s = pathJ (ι := Fin θ.1.1.1) F
    (fun t x => r.read t (C86B.failedQ b ε hor θ.1 x)) (fun i => FH.C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 i)) (fun i => τ (θ.1.2 i) (θ.1.1.2.1 i)) 0 := rfl
  rw [eq]
  refine (leg_path S F _ _ _).trans ?_
  -- the events
  have ev : ∑ i, (4 * ∑ e ∈ S, ‖τ (θ.1.2 i) (θ.1.1.2.1 i) e‖ₑ) * ∏ l ∈ @Finset.erase _ (fun x y => Classical.propDecidable (x = y)) Finset.univ i, ‖FH.C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 l)‖ₑ ≤
      er (4*B) * marks I (mk1 b ε hor d) θ.1 := by
    unfold marks
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have p1 : ∏ l ∈ @Finset.erase _ (fun x y => Classical.propDecidable (x = y)) Finset.univ i, ‖FH.C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 l)‖ₑ ≤ 1 := by
      refine Finset.prod_le_one' fun l _ => ?_
      rw [← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_one.2 ?_
      unfold FH.C86Z.Physical.factor; split_ifs <;> simp
    refine (mul_le_mul_left' p1 _).trans ?_
    rw [mul_one]
    by_cases ht : θ.1.2 i ∈ I
    · rw [Set.indicator_of_mem ht, Pi.one_apply, one_mul]
      have := sum_enorm S _ (hp.vert (θ.1.2 i) (θ.1.1.2.1 i))
      refine (mul_le_mul_left' this _).trans (le_of_eq ?_)
      unfold mk1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), show (4:ℝ≥0∞) = er 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; push_cast
      change 4 * (B * (1 + ((θ.1.1.2.1 i).1.deg : ℝ))) = 4 * B * (1 + ((θ.1.1.2.1 i).1.deg : ℝ))
      ring
    · have : ∑ e ∈ S, ‖τ (θ.1.2 i) (θ.1.1.2.1 i) e‖ₑ = 0 := Finset.sum_eq_zero fun e he => by rw [hI.vert e he _ ht]; simp
      rw [this, mul_zero]; exact zero_le _
  refine (mul_le_mul_left' ev _).trans ?_
  -- the value
  have fv : ‖F‖ₑ ≤ GZ b ε P hor d J κ a.1 * er (Real.exp (-((κ-1) * (pmC d J P hor).kE (((init b ε P hor d J κ).lab a).marks θ)))) := by
    by_cases h0 : F = 0
    · rw [h0]; simp
    have h0' : (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) else 0) ≠ 0 := h0
    have hc : cfg b ε hor d J a.1 θ.1 := by
      by_contra h
      exact h0' (if_neg h)
    have hF : F = f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) := if_pos hc
    have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := by
      intro k e
      apply h0
      rw [hF]
      unfold f0 swF
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp
    have hl : ((pmC d J P hor).kE (((init b ε P hor d J κ).lab a).marks θ) : ℝ) ≤ kZ 18 1 J a.1 θ.1 := by
      refine le_trans ?_ (heads_le hD b ε hor a.1 θ.1 (orient θ).2 hc hn)
      show (((((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J a.1).filter fun z => z.head = true).card : ℕ) : ℝ) ≤ _
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have l0 : (0:ℝ) ≤ (pmC d J P hor).kE (((init b ε P hor d J κ).lab a).marks θ) := Nat.cast_nonneg _
    have hf := FH.W13.Phys.f0_unit (b := b) (ε := ε) (P := P) (hor := hor) (J := J) hD.τpos g0 (κ := κ) (Z := a.1) γ.1 θ.1
    rw [← hF] at hf
    rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal hf).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal a.2.2.2.2]
    refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) _
    rcases le_total 1 κ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ κ - 1)]
    · have : 0 ≤ κ * kZ 18 1 J a.1 θ.1 := mul_nonneg hκ (l0.trans hl)
      nlinarith
  refine (mul_le_mul_right' fv _).trans (le_of_eq ?_)
  unfold phi; ring

/-- the integral of the majorant against the tilted law -/
theorem phi_int (hB : 0 ≤ B) (mI : MeasurableSet I) (a : (init b ε P hor d J κ).ι) {x : ℝ≥0∞}
    (h : ∫⁻ ω, er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 ω) * marks I (mk1 b ε hor d) ω ∂(nu (Ysy b ε hor d) (P.τ * P.μ) 1 J a.1) ≤ x) :
    ∫⁻ θ, phi b ε P hor d J κ B I a.1 θ.1 ∂((init b ε P hor d J κ).lab a).π₀ ≤ er (4*B) * x := by
  have mt : Measurable fun ω : (Ysy b ε hor d).Ω => er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 ω) := (tilt_meas zero_le_one).ennreal_ofReal
  have mm := marks_meas (Y := Ysy b ε hor d) mI (mk1 b ε hor d)
  refine (primitive_clock b ε P hor d J κ 0 a (fun θ => phi b ε P hor d J κ B I a.1 θ.1)
    (fun ω => er (4*B) * (er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 ω) * marks I (mk1 b ε hor d) ω)) ((mt.mul mm).const_mul _) fun θ => le_of_eq ?_).trans ?_
  · have t0 : er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 θ.1) ≠ 0 := (ENNReal.ofReal_pos.2 (tilt_pos _)).ne'
    have e : (er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 θ.1))⁻¹ * er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 θ.1) = 1 := ENNReal.inv_mul_cancel t0 ENNReal.ofReal_ne_top
    unfold phi
    calc _ = GZ b ε P hor d J κ a.1 * (((er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 θ.1))⁻¹ * er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 θ.1)) * (er (4*B) * marks I (mk1 b ε hor d) θ.1)) := by rw [e, one_mul]
      _ = _ := by ring
  · rw [lintegral_const_mul _ (mt.mul mm)]
    exact mul_le_mul_left' h _

/-- **the clock of one primary label**, on the restriction to any set of histories -/
theorem start_lab (hD : D.Good) (hp : Interface.Probes b ε hor d J r ρ τ B) (hI : Carried b ε hor d ρ τ S I) (hκ : 0 ≤ κ)
    (Tq : Set (HB d J)) (a : (init b ε P hor d J κ).ι) {Λ : ℝ}
    (h : ∫⁻ ω, er (FH.AR.tilt κ 18 1 (gtF D ε) J a.1 ω) * marks I (mk1 b ε hor d) ω ∂(nu (Ysy b ε hor d) (P.τ * P.μ) 1 J a.1) ≤
      er (4 * a.1.card * Real.exp (-(Λ * a.1.card))) * volume I) :
    LabClock (M := FH.RiskH.NP.Part.keep (pmC d J P hor) Tq) (evs S) κ
      (er (((init b ε P hor d J κ).lab a).m * Real.exp (-(Λ * ((init b ε P hor d J κ).lab a).m)) * (16*B)) * volume I)
      (RQ.resL Tq ((primaryJ b ε P hor d J κ r τ 0).lab a)) := by
  have b0 : 0 ≤ B := zero_le_one.trans hp.one
  refine ⟨fun θ => phi b ε P hor d J κ B I a.1 θ.1, ?_, (phi_int b0 hI.meas a h).trans (le_of_eq ?_), ae_of_all _ fun θ s _ ω G => prim_leg hD hp hI hκ a ω.1 G θ s⟩
  · exact ((marks_meas (Y := Ysy b ε hor d) hI.meas _).comp measurable_fst).const_mul _ |>.const_mul _
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    change 4 * B * (4 * (a.1.card : ℝ) * Real.exp (-(Λ * a.1.card))) = a.1.card * Real.exp (-(Λ * a.1.card)) * (16*B)
    ring

#print axioms prim_leg
#print axioms start_lab
end FH.B86S
