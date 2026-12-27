/-
FH.W13_Start. The probed starting family: jet majorant of one marked configuration through order four. The field is
switched to the unit skew direction and its entries are then extracted; every letter pays its degree, every failed
piece its footprint, so the mass is at most `C (1+k)^4 Γ exp(-κ k)`.
-/
import FH.W13_InReg
import FH.C86Z_Primary
import FH.C86B_Pieces
import FH.R6_Head
import FH.R6_In5
import FH.B86S_Ready
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical
open FH.W13.Slot (vacant)

/-! ### affine factors whose constant part is at most one -/
section affine
variable {α : Type} [Fintype α] {ι : Type*} [Fintype ι]

theorem affine_product (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ι → Jet α) :
    (∏ i, (Jet.base (a i) + X i)).mass ≤ Real.exp (∑ i, (X i).mass) := by
  rw [Real.exp_sum]
  refine (Jet.mass_prod _ _).trans (Finset.prod_le_prod (fun _ _ => Jet.mass_nn _) fun i _ => ?_)
  refine (Jet.mass_add _ _).trans ?_
  have h : (Jet.base (a i) : Jet α).mass ≤ 1 := by rw [Jet.mass_base]; exact ha i
  linarith [Real.add_one_le_exp (X i).mass]

theorem affine_bound {C : ℝ} (hC : 1 ≤ C) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ι → Jet α) (V : Jet α)
    (hx : ∀ i, X i vacant = 0) (h0 : V vacant = 0) (ho : ∑ i, (X i).mass ≤ C) (hv : V.mass ≤ C) :
    ((∏ i, (Jet.base (a i) + X i)) * FH.C86Z.expJ V).mass ≤ 3 * Real.exp 1 * C^4 := by
  have hp := zero_lt_one.trans_le hC
  have hn := (inv_pos.mpr hp).le
  have hi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hx' : ∑ i, (Jet.dilate C⁻¹ (X i)).mass ≤ 1 := by
    refine (Finset.sum_le_sum (fun i h => Jet.dilate_upper hn hi (hx i))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ho hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hv' : (Jet.part (Jet.dilate C⁻¹ V)).mass ≤ 1 := by
    rw [← Jet.dilate_part]
    refine (Jet.dilate_upper hn hi (Jet.part_vacant V)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Jet.mass_part V).trans hv) hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hb : ∀ z : ℂ, Jet.dilate C⁻¹ (Jet.base z : Jet α) = Jet.base z := by
    intro z
    ext u
    rw [Jet.dilate_cf, Jet.base_cf]
    split_ifs with h
    · subst h
      have : (Slot.supp (vacant : Slot α)).card = 0 := by rw [Finset.card_eq_zero]; exact Slot.supp_eq_empty.mpr rfl
      rw [this, pow_zero, one_mul]
    · simp
  have key : (Jet.dilate C⁻¹ ((∏ i, (Jet.base (a i) + X i)) * FH.C86Z.expJ V)).mass ≤ Real.exp 1 * 3 := by
    rw [Jet.exp_eq, map_mul, map_prod, Jet.dilate_exp]
    simp only [map_add, hb]
    refine (Jet.mass_mul _ _).trans (mul_le_mul ((affine_product a ha _).trans (Real.exp_le_exp.mpr hx')) ?_
      (Jet.mass_nn _) (Real.exp_pos _).le)
    have := Jet.exp_small hv'
    rwa [Jet.dilate_vacant, h0, Complex.zero_re, Real.exp_zero, one_mul] at this
  have b := (Jet.dilate_lower (inv_pos.mpr hp).le hi _).trans key
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hp _)] at b
  exact b.trans_eq (by ring)
end affine

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

theorem path_mass {ι : Type*} [Fintype ι] {C : ℝ} (hC : 1 ≤ C) (z : ℂ) (f : T → Pl d → ℂ) (a : ι → ℂ)
    (g : ι → E → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hf : 4 * ∑ t, ∑ x, ‖f t x‖ ≤ C) (hg : 4 * ∑ i, ∑ e, ‖g i e‖ ≤ C) :
    (pathJ (T := T) (X := Pl d) z f a g 0).mass ≤ ‖z‖ * (3 * Real.exp 1 * C^4) := by
  have h1 : (Jet.base 1 : Jet (Coord T (Pl d) E)) = 1 := map_one Jet.scalar
  have e : pathJ (T := T) (X := Pl d) z f a g 0 = Jet.base z *
      ((∏ i, (Jet.base (a i) + linear (eventOnly (T := T) (X := Pl d) (g i)))) * FH.C86Z.expJ (linear (exposure (E := E) f))) := by
    unfold pathJ FH.C86Z.weight eventJ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.exp_zero, h1, one_mul]
    rw [mul_comm (FH.C86Z.expJ _)]
  rw [e]
  refine (Jet.mass_mul _ _).trans ?_
  rw [Jet.mass_base]
  refine mul_le_mul_of_nonneg_left (affine_bound hC a ha _ _ (fun i => zero_linear _) (zero_linear _) ?_ ?_) (norm_nonneg _)
  · refine (Finset.sum_le_sum fun i _ => linear_mass_event (T := T) (g i)).trans ?_
    rw [← Finset.mul_sum]; exact hg
  · refine (mass_linear _).trans (le_trans (le_of_eq ?_) hf)
    rw [Fintype.sum_sum_type]
    simp only [exposure, norm_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]

/-! ### the unit skew field -/
theorem fy_unit {s : FHG.Shape} (l : Lt s) : ‖l.fy (turn 1)‖ = 1 := by
  unfold Lt.fy turn
  simp

theorem sw_unit (hτ : 0 < D.τ) (ω : (Ysy b ε hor d).Ω) :
    ‖swF b ε P hor d J (turn 1) ω‖ ≤ jet (P.τ * P.μ) (J * 1) ω := by
  have hy2 : (turn 1 : C.Fld) 2 = 0 := by simp [turn]
  generalize hy : (turn 1 : C.Fld) = y at hy2
  unfold swF jet
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
  · rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [norm_mul, norm_sg, one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    set l := (ω.1.2.1 k).1
    set z := sit b (FHG.tor d) (l.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1
    have e : ‖(Ysy b ε hor d).m0 l (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖(Ysy b ε hor d).m1 l (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ = D.τ * Real.exp (ysF * l.deg) * ‖z‖ := by
      have n : ‖((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z‖ = D.τ * Real.exp (ysF * l.deg) * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      show ‖(if l.skew then (0:ℂ) else ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z)‖ + ‖(if l.skew then ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z else (0:ℂ))‖ = _
      split_ifs
      · rw [norm_zero, zero_add, n]
      · rw [norm_zero, add_zero, n]
    rw [e]
    have := (hy ▸ fy_unit l).le.trans (Real.one_le_exp (by unfold ysF; positivity : 0 ≤ ysF * l.deg))
    gcongr
  · unfold decay
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
    rw [mul_one]
    have r : (-((∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (Ysy b ε hor d).en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) : ℂ) + y 2 * (qin b ε hor d J ω : ℂ)).re =
        -(∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (Ysy b ε hor d).en l + 6 * ysF - P.τ * P.μ * b.q l) + (y 2).re * qin b ε hor d J ω := by simp
    rw [r]
    have i1 := stt_int b ε hor d ω (fun l => (Ysy b ε hor d).en l + 6 * ysF - P.τ * P.μ * b.q l) 0 J
    have i2 := stt_int b ε hor d ω (fun l => b.q l) 0 J
    have i3 := stt_int b ε hor d ω (fun l => (Ysy b ε hor d).en l - P.τ * P.μ * b.q l) 0 J
    unfold qin
    have e1 := intervalIntegral.integral_add i1.neg (i2.const_mul (y 2).re)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    refine le_of_eq_of_le e1.symm ?_
    refine intervalIntegral.integral_mono_on (Nat.cast_nonneg J) (i1.neg.add (i2.const_mul _)) i3.neg fun t _ => ?_
    simp only [Pi.neg_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    cases stt ω t x with
    | none => simp
    | some l =>
      show -((Ysy b ε hor d).en l + 6 * ysF - P.τ * P.μ * b.q l) + (y 2).re * b.q l ≤ -((Ysy b ε hor d).en l - P.τ * P.μ * b.q l)
      have h1 : |(y 2).re| ≤ ysF := by simp [hy2, ysF]
      have h2 := q_le b l
      have h3 : (y 2).re * b.q l ≤ ysF * 6 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by unfold ysF; norm_num))
      linarith

theorem f0_unit (hτ : 0 < D.τ) (hg : 0 ≤ D.g) {κ : ℝ} {Z : Finset (Sl d × Fin J)} (ω : Hs d) (θ : (Ysy b ε hor d).Ω) :
    ‖f0 b ε P hor d J κ Z ω θ (turn 1)‖ ≤ (GZ b ε P hor d J κ Z).toReal * Real.exp (-(κ * kZ 18 1 J Z θ)) := by
  unfold f0
  have hT := Tfail_nonneg (Y := (Ysy b ε hor d)) (β := J*1) (by positivity) θ
  have h1 : ‖swF b ε P hor d J (turn 1) θ / (jet (P.τ * P.μ) (J * 1) θ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (jet_nonneg _ _ _)]
    exact div_le_one_of_le₀ (sw_unit hτ _) (jet_nonneg _ _ _)
  have h2 : (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ ≤ Real.exp (-(κ * kZ 18 1 J Z θ)) := by
    unfold AR.tilt; rw [← Real.exp_neg]; refine Real.exp_le_exp.2 ?_
    have : 0 ≤ gtF D ε * Tfail (J*1) θ / 16 := by unfold gtF; positivity
    linarith
  have h3 : ‖(if veto b ε hor d J ω θ then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have p := (AR.tilt_pos (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (M := J) (Z := Z) θ).le
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (inv_nonneg.2 p)]
  have q := inv_nonneg.2 p
  calc _ ≤ (GZ b ε P hor d J κ Z).toReal * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ * 1 * 1 := mul_le_mul (mul_le_mul le_rfl h1 (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg q)) h3 (norm_nonneg _) (by rw [mul_one]; exact mul_nonneg ENNReal.toReal_nonneg q)
    _ ≤ _ := by rw [mul_one, mul_one]; gcongr

#print axioms path_mass
#print axioms f0_unit
end FH.W13.Phys
