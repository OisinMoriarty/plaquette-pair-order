/-
FH.R6_Den: **the density in the field** for `pmC` (`denC : Den6`), with the explicit constant `cW P = 14 + 33282·2·(1 + |ν|)`: entire in the field, and `w^i_{Q,y} = e^ζ` with `|ζ| ≤ C₅‖y‖(K_i + s³)` for `‖y‖ ≤ 1/8`. Also `Kmeas`. No axioms, no `sorry`.
-/
import FH.R6_C2
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- a logarithm near 1 -/
lemma log1 {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : ∃ ζ : ℂ, Complex.exp ζ = 1 + z ∧ ‖ζ‖ ≤ 2 * ‖z‖ := by
  have ne : ∀ w ∈ Metric.closedBall (0:ℂ) (1 / 2), 1 + w ∈ Complex.slitPlane := fun w hw => by
    have h1 : ‖w‖ ≤ 1 / 2 := by simpa using hw
    refine .inl ?_
    have := (abs_le.1 ((Complex.abs_re_le_norm w).trans h1)).1
    simp only [Complex.add_re, Complex.one_re]; linarith
  have D : ∀ w ∈ Metric.closedBall (0:ℂ) (1 / 2), HasDerivWithinAt (fun w => Complex.log (1 + w)) (1 / (1 + w)) (Metric.closedBall 0 (1 / 2)) w := fun w hw =>
    (((hasDerivAt_id w).const_add 1).clog (ne w hw)).hasDerivWithinAt
  have B : ∀ w ∈ Metric.closedBall (0:ℂ) (1 / 2), ‖1 / (1 + w)‖ ≤ 2 := fun w hw => by
    have h1 : ‖w‖ ≤ 1 / 2 := by simpa using hw
    have h2 : 1 / 2 ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le (1:ℂ) (-w); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
  have k := (convex_closedBall (0:ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le D B (Metric.mem_closedBall_self (by norm_num)) (show z ∈ Metric.closedBall (0:ℂ) (1 / 2) by simpa using h)
  refine ⟨Complex.log (1 + z), Complex.exp_log (Complex.slitPlane_ne_zero (ne z (by simpa using h))), ?_⟩
  simpa using k
/-- one action -/
lemma ta_exp (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (a : Ac d) : ∃ ζ : ℂ, ta hor y a = Complex.exp ζ ∧ ‖ζ‖ ≤ 14 * ‖y‖ * (if isMv a = true then 1 else 0) := by
  have yi : ∀ i, ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y
  have y0 := norm_nonneg y
  cases a with
  | inr p => exact ⟨0, by simp [ta], by rw [norm_zero]; split_ifs <;> positivity⟩
  | inl e =>
    obtain ⟨e, he⟩ := e
    cases e with
    | pin x a a' => exact ⟨0, by simp [ta, dpl, FHG.skw], by rw [norm_zero]; split_ifs <;> positivity⟩
    | move x h a b a' b' =>
      have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
      have sk := FHG.skw_le hor x h a b a' b' ok
      have dp : ∀ k, |dpl k (.move x h a b a' b')| ≤ 2 := fun k => by
        unfold dpl; dsimp only; split_ifs
        · cases a <;> cases a' <;> simp [Letter.n] <;> norm_num
        · norm_num
      have z1 : ‖y 3 * (FHG.skw hor (.move x h a b a' b') : ℂ)‖ ≤ 2 * ‖y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]; exact mul_le_mul sk (yi 3) (norm_nonneg _) (by norm_num)
      obtain ⟨ζ, h1, h2⟩ := log1 (z := y 3 * (FHG.skw hor (.move x h a b a' b') : ℂ)) (z1.trans (by linarith))
      refine ⟨(y 0 * dpl true (.move x h a b a' b') + y 1 * dpl false (.move x h a b a' b')) + ζ, by rw [Complex.exp_add, h1]; rfl, ?_⟩
      have w : ∀ i k, ‖y i * (dpl k (.move x h a b a' b') : ℂ)‖ ≤ 2 * ‖y‖ := fun i k => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (dp k) (yi i) (norm_nonneg _) (by norm_num)
      rw [if_pos (show isMv (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d) = true from rfl)]
      have := norm_add_le (y 0 * (dpl true (.move x h a b a' b') : ℂ) + y 1 * dpl false (.move x h a b a' b')) ζ
      have := norm_add_le (y 0 * (dpl true (.move x h a b a' b') : ℂ)) (y 1 * dpl false (.move x h a b a' b'))
      have := w 0 true; have := w 1 false
      linarith
def cW (P : Params) : ℝ := 14 + 33282 * (1 + |P.ν|)
theorem wchgC (P : Params) (hor : Bool) (Q : CbB d J) (ω : HB d J) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) : ∃ ζ : ℂ, wiT Q.1 P hor J y ω.1 = Complex.exp ζ ∧ ‖ζ‖ ≤ cW P * ‖y‖ * (KiB Q ω + Q.1.s ^ 3) := by
  classical
  obtain ⟨Q, hcu, s1, hsd, hsJ, hL⟩ := Q
  have hcu' := hcu
  obtain ⟨-, hLL, hLs, hlen⟩ := hcu'
  dsimp only at *
  have hl : Q.len < J := by rw [hlen]; linarith
  have h1 : Q.L1 ≤ d := by omega
  have h2 : Q.L2 ≤ d := by omega
  have y0 := norm_nonneg y
  choose z hz1 hz2 using fun a : Ac d => ta_exp (d := d) hor hy a
  let ζ := (∑ i, if inA Q J (ω.1.2 i, ω.1.1.2.2 i) then z (ω.1.1.2.2 i) else 0) + y 2 * (ocR J ω.1 (fun x t => inS Q x ∧ inT Q J t) - P.ν * Q.vol : ℝ)
  refine ⟨ζ, ?_, ?_⟩
  · unfold wiT; simp only [ζ]
    rw [Complex.exp_add, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact hz1 _
    · exact Complex.exp_zero.symm
  · have a : ‖∑ i, if inA Q J (ω.1.2 i, ω.1.1.2.2 i) then z (ω.1.1.2.2 i) else 0‖ ≤ 14 * ‖y‖ * (KiB ⟨Q, hcu, s1, hsd, hsJ, hL⟩ ω : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => 14 * ‖y‖ * (if isMv (ω.1.1.2.2 i) = true ∧ inA Q J (ω.1.2 i, ω.1.1.2.2 i) then (1:ℝ) else 0)) fun i _ => ?_).trans (le_of_eq ?_))
      · by_cases q : inA Q J (ω.1.2 i, ω.1.1.2.2 i)
        · simp only [if_pos q, and_iff_left q]; exact hz2 _
        · simp only [if_neg q, norm_zero, and_iff_right_iff_imp]; split_ifs <;> positivity
      · rw [← Finset.mul_sum, Finset.sum_boole]; rfl
    have S1 : ((bs Q d).card : ℝ) * Q.len ≤ 16641 * Q.s ^ 3 := by
      have L1 : (Q.L1 : ℝ) ≤ 129 * Q.s := by
        have := (abs_le.1 hLs).2; simp only [b₀] at this; norm_num at this; linarith
      rw [bs_card Q h1 h2, ← hLL, hlen]; push_cast
      have : (0:ℝ) ≤ Q.L1 := Nat.cast_nonneg _
      have h3 : (Q.L1:ℝ) * Q.L1 ≤ (129 * Q.s) * (129 * Q.s) := by gcongr
      calc _ ≤ (129 * Q.s) * (129 * Q.s) * Q.s := by gcongr
        _ = _ := by ring
    have V : Q.vol = (bs Q d).card * Q.len := by rw [bs_card Q h1 h2]; unfold Box.vol; push_cast; ring
    have oc := ocR_bd Q hl ω.1
    have s3 : 0 ≤ Q.s ^ 3 := by positivity
    have b : ‖y 2 * ((ocR J ω.1 (fun x t => inS Q x ∧ inT Q J t) - P.ν * Q.vol : ℝ) : ℂ)‖ ≤ ‖y‖ * (33282 * (1 + |P.ν|) * Q.s ^ 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (norm_le_pi_norm y 2) ?_ (abs_nonneg _) y0
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg oc.1, abs_mul, V, abs_of_nonneg (by have := Q.hlen; positivity : (0:ℝ) ≤ (bs Q d).card * Q.len)]
      have := mul_le_mul_of_nonneg_left S1 (abs_nonneg P.ν)
      nlinarith [oc.2, abs_nonneg P.ν]
    have K0 : (0:ℝ) ≤ KiB ⟨Q, hcu, s1, hsd, hsJ, hL⟩ ω := Nat.cast_nonneg _
    refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
    unfold cW
    have c0 : 0 ≤ 33282 * (1 + |P.ν|) := by positivity
    have := mul_nonneg (mul_nonneg c0 y0) K0
    have := mul_nonneg y0 s3
    nlinarith
theorem winzC (P : Params) (hor : Bool) (Q : Box) (ω : Hs d) : Differentiable ℂ fun y : C.Fld => wiT Q P hor J y ω := by
  classical
  unfold wiT
  have e : ∀ i, Differentiable ℂ fun y : C.Fld => y i := fun i => differentiable_apply i
  refine Differentiable.mul ?_ (((e 2).mul_const _).cexp)
  suffices h : ∀ i, Differentiable ℂ fun y : C.Fld => (if inA Q J (ω.2 i, ω.1.2.2 i) then ta hor y (ω.1.2.2 i) else 1 : ℂ) by
    intro y
    have H : ∀ T : Finset (Fin ω.1.1), DifferentiableAt ℂ (fun y : C.Fld => ∏ i ∈ T, (if inA Q J (ω.2 i, ω.1.2.2 i) then ta hor y (ω.1.2.2 i) else 1 : ℂ)) y := fun T => by
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
      | insert a T ha ih => simp only [Finset.prod_insert ha]; exact (h a y).mul ih
    exact H _
  intro i
  split_ifs
  · cases ω.1.2.2 i with
    | inl a =>
      have a1 : Differentiable ℂ fun y : C.Fld => y 0 * (dpl true a.1 : ℂ) + y 1 * (dpl false a.1 : ℂ) := ((e 0).mul_const _).add ((e 1).mul_const _)
      have a2 : Differentiable ℂ fun y : C.Fld => 1 + y 3 * (FHG.skw hor a.1 : ℂ) := ((e 3).mul_const _).const_add 1
      exact a1.cexp.mul a2
    | inr p => exact differentiable_const _
  · exact differentiable_const _
theorem denC (P : Params) (hor : Bool) {C₅ : ℝ} (hC : cW P ≤ C₅) : Den6 (pmC d J P hor) KiB C₅ where
  winz Q ω := (winzC P hor Q.1 ω.1).differentiableOn
  wchg Q ω y hy hs := by
    obtain ⟨ζ, h1, h2⟩ := wchgC P hor Q ω hy
    refine ⟨ζ, h1, h2.trans ?_⟩
    have s0 : (0:ℝ) ≤ Q.1.s := zero_le_one.trans hs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg y)) (by positivity)
end FH.R6
#print axioms FH.R6.denC
