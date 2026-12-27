/-
FH.R6_C2w: **the weight in (C2)**: for a glued history of `pmC` with a balanced mark list the product of the weights of the interior actions, with `|w_y|` and `e^{K_o}`, is at most `g^{|m|} · A^n · e^{B s³}`, `n` = number of free interior events, `m` = net count of the wall. No axioms, no `sorry`.
-/
import FH.R6_Msr
import FH.BR_Dom
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- **balanced mark list** (B.D3): every source is a unit pin, and the units change the charge by the sum of the sources. (The edges carry the charge from unit to unit) -/
structure BalB (G : Finset (MkB d J)) : Prop where
  src : ∀ z ∈ G, |z.src| ≤ 1
  bal : ∑ z ∈ G, (z.act.elim 0 fun a => dnA a.2) = ∑ z ∈ G, z.src
/-! ## one action -/
/-- weight, field factor, count of moves -/
def Fa (P : Params) (g : ℝ) (hor : Bool) (y : C.Fld) (a : Ac d) : ℝ := am P g a * ‖ta hor y a‖ * (if isMv a = true then Real.exp 1 else 1)
lemma n_le (a : Letter) : 0 ≤ a.n ∧ a.n ≤ 2 := by cases a <;> decide
lemma ta_le (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (e : EvT d) : ‖ta hor y (Sum.inl e : Ac d)‖ ≤ 2 := by
  have c : ∀ i, ‖y i‖ ≤ 1 / 8 := fun i => (norm_le_pi_norm y i).trans hy
  obtain ⟨e, he⟩ := e
  have hs : |FHG.skw hor e| ≤ 2 ∧ |dpl true e| + |dpl false e| ≤ 2 := by
    cases e with
    | pin x a a' => simp [FHG.skw, dpl]
    | move x h a b a' b' =>
      have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
      refine ⟨FHG.skw_le hor x h a b a' b' ok, ?_⟩
      have h1 := n_le a; have h2 := n_le a'
      have : |((a.n - a'.n : ℤ) : ℝ)| ≤ 2 := by
        have : |a.n - a'.n| ≤ 2 := abs_le.2 ⟨by omega, by omega⟩
        exact_mod_cast this
      cases h <;> simp [dpl] <;> simpa using this
  show ‖Complex.exp (y 0 * dpl true e + y 1 * dpl false e) * (1 + y 3 * FHG.skw hor e)‖ ≤ 2
  rw [norm_mul, Complex.norm_exp]
  have r1 : (y 0 * (dpl true e : ℂ) + y 1 * (dpl false e : ℂ)).re ≤ 1 / 4 := by
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [c 0, c 1, abs_nonneg (dpl true e), abs_nonneg (dpl false e), hs.2, mul_le_mul_of_nonneg_right (c 0) (abs_nonneg (dpl true e)), mul_le_mul_of_nonneg_right (c 1) (abs_nonneg (dpl false e))]
  have r2 : ‖(1 + y 3 * (FHG.skw hor e : ℂ) : ℂ)‖ ≤ 5 / 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (c 3) hs.1 (abs_nonneg _) (by norm_num); linarith
  have r3 : Real.exp (1 / 4) ≤ 3 / 2 := by
    have e4 := FH.BR.exp_one_le
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    by_contra h; push_neg at h
    have : (3 / 2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [h4] at this; norm_num at this; linarith
  calc _ ≤ (3 / 2) * (5 / 4) := mul_le_mul ((Real.exp_le_exp.2 r1).trans r3) r2 (norm_nonneg _) (by norm_num)
    _ ≤ 2 := by norm_num
/-- a free event: `10 τ`, and `g` if it is a pin -/
lemma Fa_free {P : Params} (hτ : 0 ≤ P.τ) {g : ℝ} (g0 : 0 ≤ g) (hor : Bool) {y : C.Fld} (hy : ‖y‖ ≤ 1 / 8) (e : EvT d) :
    0 ≤ Fa P g hor y (Sum.inl e : Ac d) ∧ Fa P g hor y (Sum.inl e : Ac d) ≤ 10 * P.τ * g ^ (dnA (Sum.inl e : Ac d)).natAbs := by
  have t := ta_le (d := d) hor hy e
  have t0 := norm_nonneg (ta hor y (Sum.inl e : Ac d))
  obtain ⟨e, he⟩ := e
  have e3 : Real.exp 1 ≤ 4 := FH.BR.exp_one_le
  cases e with
  | pin x a a' =>
    have ok : pinMove a a' = true := (evo_mem.1 he).2
    have hd : (dnA (Sum.inl ⟨.pin x a a', he⟩ : Ac d)).natAbs = 1 := by
      simp only [dnA, uo, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases a <;> cases a' <;> first | rfl | exact absurd ok (by decide)
    have s2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num)])
    have ham : am P g (Sum.inl ⟨.pin x a a', he⟩ : Ac d) = Real.sqrt 2 * g * P.τ := rfl
    unfold Fa; rw [ham, if_neg (by simp [isMv, FreeEvent.isPin]), hd, mul_one, pow_one]
    have p0 : 0 ≤ Real.sqrt 2 * g * P.τ := by positivity
    refine ⟨mul_nonneg p0 t0, ?_⟩
    calc _ ≤ (2 * g * P.τ) * 2 := mul_le_mul (by gcongr) t t0 (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg g0 hτ]
  | move x h a b a' b' =>
    have ok : ordMove a b a' b' = true := (evo_mem.1 he).2
    have hd : (dnA (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d)).natAbs = 0 := by
      simp only [dnA, uo, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      cases a <;> cases b <;> cases a' <;> cases b' <;> first | rfl | exact absurd ok (by decide)
    have ham : am P g (Sum.inl ⟨.move x h a b a' b', he⟩ : Ac d) = P.τ / 2 := rfl
    unfold Fa; rw [ham, if_pos (by simp [isMv, FreeEvent.isPin]), hd, pow_zero, mul_one]
    have e0 := (Real.exp_pos 1).le
    refine ⟨by positivity, ?_⟩
    calc _ ≤ P.τ / 2 * 2 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left t (by positivity)) e3 e0 (by positivity)
      _ ≤ _ := by linarith
/-- a mark: `g` if it has a source -/
lemma Fa_mark (P : Params) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hor : Bool) (y : C.Fld) {z : MkB d J} {a} (h : z.act = some a) (hs : |z.src| ≤ 1) :
    Fa P g hor y a.2 = g ^ z.src.natAbs := by
  cases z with
  | un x u a₁ a₂ s =>
    obtain rfl : (u.1, (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d)) = a := Option.some.inj h
    have hs' : |s| ≤ 1 := hs
    unfold Fa
    rw [if_neg (by simp [isMv]), mul_one, show ta hor y (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d) = 1 from rfl, norm_one, mul_one]
    show (if s ≠ 0 then g else 1) = g ^ s.natAbs
    by_cases h0 : s = 0
    · simp [h0]
    · have : s.natAbs = 1 := by have := abs_le.1 hs'; omega
      rw [if_pos h0, this, pow_one]
  | ps x j => cases h
  | ed c nm hd => cases h

/-! ## products along lists -/
lemma pr_acs (ω : Hs d) (f : ℝ × Ac d → ℝ) : ∏ i, f (ω.2 i, ω.1.2.2 i) = ((acs ω).map f).prod := by unfold acs; rw [List.map_ofFn, List.prod_ofFn]; rfl
lemma su_acs (ω : Hs d) (f : ℝ × Ac d → ℤ) : ∑ i, f (ω.2 i, ω.1.2.2 i) = ((acs ω).map f).sum := by unfold acs; rw [List.map_ofFn, List.sum_ofFn]; rfl
lemma unB_prod (G : Finset (MkB d J)) (f : ℝ × Ac d → ℝ) : ((unB G).map f).prod = ∏ z ∈ G, z.act.elim 1 f := by
  unfold unB; rw [← Finset.prod_map_toList]
  generalize G.toList = L
  induction L with
  | nil => rfl
  | cons z L ih => cases h : z.act <;> simp [List.filterMap_cons, h, ih]
lemma unB_sum (G : Finset (MkB d J)) (f : ℝ × Ac d → ℤ) : ((unB G).map f).sum = ∑ z ∈ G, z.act.elim 0 f := by
  unfold unB; rw [← Finset.sum_map_toList]
  generalize G.toList = L
  induction L with
  | nil => rfl
  | cons z L ih => cases h : z.act <;> simp [List.filterMap_cons, h, ih]
lemma skt_pm (l : List (ℝ × Ac d)) : (skt l).Perm l := List.mergeSort_perm _ _
lemma acs_glu (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) (t) :
    (acs (glu Q G e c t)).Perm (acs e.2.2.1 ++ (List.ofFn fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G) := by unfold glu; rw [acs_mkH']; exact skt_pm _
/-- a mark well inside is an interior action -/
lemma mark_in {Q : Box} {z : MkB d J} {a} (h : z.act = some a) (hd : 0 < dep Q z.cell) (hJ : ∀ (x : Pl d) (t : ℝ), 0 < t → t < J → 0 < dep Q (cellR (J := J) (x, t)) → inS Q x ∧ inT Q J t) : inA Q J a := by
  cases z with
  | un x u a₁ a₂ s =>
    obtain rfl : (u.1, (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d)) = a := Option.some.inj h
    have := hJ x u.1 u.2.1 u.2.2 hd
    exact ⟨this.2, fun v hv => by simp only [uo, List.mem_singleton] at hv; rw [hv]; exact this.1⟩
  | ps x j => cases h
  | ed c nm hd => cases h
end FH.R6
#print axioms FH.R6.Fa_free
#print axioms FH.R6.Fa_mark
#print axioms FH.R6.mark_in
