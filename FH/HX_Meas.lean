/-
FH.HX_Meas: Gaussian measurement of commuting observables (first half of the proof of Lemma I.8), for abstract matrices in a basis where the
observables are diagonal.  Outcomes are integrated one at a time (`gauss_one`).
-/
import FH.HX_Gauss
import FH.HX_I7

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

theorem gauss_all {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (l : κ → ℝ) (B C M : ι → κ → ℝ) (J : Finset κ) : (∀ j ∈ J, 0 < l j) → ∀ (A : ι → ℝ),
    (∀ y : κ → ℝ, 0 ≤ ∑ i ∈ s, (A i + ∑ j ∈ J, (B i j * y j + C i j * y j^2)) * ∏ j ∈ J, gw' (l j) (M i j) (y j)) →
    0 ≤ ∑ i ∈ s, (A i + ∑ j ∈ J, (B i j * M i j + C i j * ((M i j)^2 + 1 / l j))) := by
  induction J using Finset.induction_on with
  | empty => intro _ A h; simpa using h 0
  | insert j J hj ih =>
    intro hl A h
    have key := ih (fun i hi => hl i (Finset.mem_insert_of_mem hi)) (fun i => A i + (B i j * M i j + C i j * ((M i j)^2 + 1 / l j))) ?_
    · refine key.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)); rw [Finset.sum_insert hj]; ring
    · intro y
      have g := gauss_one (hl j (Finset.mem_insert_self _ _)) s
        (fun i => (A i + ∑ j ∈ J, (B i j * y j + C i j * y j^2)) * ∏ j ∈ J, gw' (l j) (M i j) (y j))
        (fun i => B i j * ∏ j ∈ J, gw' (l j) (M i j) (y j)) (fun i => C i j * ∏ j ∈ J, gw' (l j) (M i j) (y j)) (fun i => M i j) (fun t => ?_)
      · refine g.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)); ring
      · have := h (Function.update y j t)
        refine this.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        have ne : ∀ k ∈ J, Function.update y j t k = y k := fun k hk => Function.update_of_ne (fun e => hj (by rw [← e]; exact hk)) _ _
        rw [Finset.sum_insert hj, Finset.prod_insert hj, Function.update_self, Finset.sum_congr rfl fun k hk => by rw [ne k hk], Finset.prod_congr rfl fun k hk => by rw [ne k hk]]
        ring

section
variable {n κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq κ]
/-- exponent of the damping -/
def dmp (J : Finset κ) (l : κ → ℝ) (o : κ → n → ℝ) (s s' : n) : ℝ := ∑ j ∈ J, l j * (o j s - o j s')^2 / 8
theorem meas {σ H : Matrix n n ℂ} (hσ : IsState σ) (J : Finset κ) (o : κ → n → ℝ) (c k l : κ → ℝ) (hl : ∀ j ∈ J, 0 < l j) (E0 : ℝ)
    (h : ∀ (y : κ → ℝ) (v : Vec n), (E0 - 1/2 * ∑ j ∈ J, k j * y j^2) * ‖v‖^2 ≤ (ev v (H - diagonal fun s => ((∑ j ∈ J, c j * y j * o j s : ℝ) : ℂ))).re) :
    E0 + ∑ j ∈ J, (c j * (∑ s, (σ s s).re * o j s^2) - k j / 2 * (∑ s, (σ s s).re * o j s^2 + 1 / l j)) ≤
      ∑ i : n × n, (σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) := by
  have tr1 : ∑ s, (σ s s).re = 1 := by have := congrArg Complex.re hσ.tr; rw [trace, Complex.re_sum] at this; simpa using this
  have key := gauss_all (Finset.univ : Finset (n × n)) l (fun i j => if i.1 = i.2 then -((σ i.1 i.1).re * c j * o j i.1) else 0)
    (fun i j => if i.1 = i.2 then (σ i.1 i.1).re * (k j / 2) else 0) (fun i j => (o j i.1 + o j i.2) / 2) J hl
    (fun i => (σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) - if i.1 = i.2 then (σ i.1 i.1).re * E0 else 0) (fun y => ?_)
  · have e : ∀ i : n × n, ((σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) - if i.1 = i.2 then (σ i.1 i.1).re * E0 else 0) +
        ∑ j ∈ J, ((if i.1 = i.2 then -((σ i.1 i.1).re * c j * o j i.1) else 0) * ((o j i.1 + o j i.2) / 2) + (if i.1 = i.2 then (σ i.1 i.1).re * (k j / 2) else 0) * (((o j i.1 + o j i.2) / 2)^2 + 1 / l j)) =
        (σ i.1 i.2 * H i.2 i.1).re * Real.exp (-dmp J l o i.1 i.2) - (if i.1 = i.2 then (σ i.1 i.1).re * E0 + ∑ j ∈ J, (c j * ((σ i.1 i.1).re * o j i.1^2) - k j / 2 * ((σ i.1 i.1).re * o j i.1^2 + (σ i.1 i.1).re * (1 / l j))) else 0) := by
      intro i; split_ifs with hi
      · rw [← hi]
        have : ∑ j ∈ J, (-((σ i.1 i.1).re * c j * o j i.1) * ((o j i.1 + o j i.1) / 2) + (σ i.1 i.1).re * (k j / 2) * (((o j i.1 + o j i.1) / 2)^2 + 1 / l j)) =
            -∑ j ∈ J, (c j * ((σ i.1 i.1).re * o j i.1^2) - k j / 2 * ((σ i.1 i.1).re * o j i.1^2 + (σ i.1 i.1).re * (1 / l j))) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      · simp
    simp only [e] at key
    rw [Finset.sum_sub_distrib, sub_nonneg] at key
    refine le_trans (le_of_eq ?_) key
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, tr1, one_mul, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, tr1, one_mul]
  · let K : n → ℝ := fun s => Real.exp (-∑ j ∈ J, l j * (y j - o j s)^2 / 4)
    let D : Matrix n n ℂ := diagonal fun s => (K s : ℂ)
    let e0 : ℝ := E0 - 1/2 * ∑ j ∈ J, k j * y j^2
    let R : Matrix n n ℂ := H - (diagonal fun s => ((∑ j ∈ J, c j * y j * o j s : ℝ) : ℂ)) - (e0 : ℂ) • 1
    have Dh : Dᴴ = D := by show (diagonal _)ᴴ = _; rw [diagonal_conjTranspose]; congr 1; funext s; simp
    have p : 0 ≤ (ex σ (D * R * D)).re := by
      refine ex_nonneg hσ fun v => ?_
      have h1 : ev v (D * R * D) = ev (act D v) R := by unfold ev; rw [mul_assoc, act_mul, act_mul]; nth_rw 1 [← Dh]; rw [← inner_act_left]
      rw [h1]; have := h y (act D v)
      show 0 ≤ (ev _ (H - _ - _)).re
      rw [Cut.ev_sub', ev_smul, ev_one, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]; exact sub_nonneg.mpr this
    refine p.trans (le_of_eq ?_)
    unfold ex; rw [trace, Complex.re_sum, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [diag_apply, mul_apply, Complex.re_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
    have kk : K s' * K s = Real.exp (-dmp J l o s s') * ∏ j ∈ J, gw' (l j) ((o j s + o j s') / 2) (y j) := by
      simp only [K, gw', dmp]; rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]; congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have en : (D * R * D) s' s = ((K s' * K s : ℝ) : ℂ) * R s' s := by
      simp only [D]; rw [mul_diagonal, diagonal_mul]; push_cast; ring
    rw [en, mul_left_comm, Complex.re_ofReal_mul]
    by_cases hs : s = s'
    · subst hs
      have w1 : dmp J l o s s = 0 := by unfold dmp; exact Finset.sum_eq_zero fun j _ => by simp
      have rr : R s s = H s s - ((∑ j ∈ J, c j * y j * o j s + e0 : ℝ) : ℂ) := by simp [R]; ring
      rw [kk, rr, mul_sub, Complex.sub_re, Complex.re_mul_ofReal]
      simp only [if_true, w1, neg_zero, Real.exp_zero, one_mul, mul_one, e0]
      rw [mul_comm (∏ j ∈ J, _)]; congr 1
      rw [Finset.sum_add_distrib, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have a1 : ∑ i ∈ J, (σ s s).re * (c i * y i * o i s) = - ∑ j ∈ J, -((σ s s).re * c j * o j s) * y j := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have a2 : ∑ i ∈ J, (σ s s).re * (1/2 * (k i * y i^2)) = ∑ j ∈ J, (σ s s).re * (k j / 2) * y j^2 := Finset.sum_congr rfl fun j _ => by ring
      rw [a1, a2]; ring
    · have rr : R s' s = H s' s := by simp [R, Ne.symm hs]
      rw [kk, rr]; simp only [if_neg hs]; simp; ring

/-- test operator -/
def tst (s s' : n) (u : ℂ) : Matrix n n ℂ := fun i j => if i = s then (if j = s then u else if j = s' then 1 else 0) else 0
/-- `|σ_{ss'}| ≤ (σ_ss + σ_s's')/2` -/
lemma st_off {σ : Matrix n n ℂ} (hσ : IsState σ) (s s' : n) : ‖σ s s'‖ ≤ ((σ s s).re + (σ s' s').re) / 2 := by
  by_cases h : s = s'
  · subst h
    have him : (σ s s).im = 0 := by have := congrFun (congrFun hσ.herm s) s; rw [conjTranspose_apply] at this; have := congrArg Complex.im this; simp at this; linarith
    have hp : 0 ≤ (σ s s).re := by
      have := hσ.pos (EuclideanSpace.single s 1); simpa [ev, act, EuclideanSpace.inner_single_left, toEuclideanLin_apply, mulVec_single] using this
    have : σ s s = ((σ s s).re : ℂ) := Complex.ext (by simp) (by simpa using him)
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.ofReal_re]; linarith
  · obtain ⟨u, hu, hu2⟩ : ∃ u : ℂ, conj u * u = 1 ∧ u * σ s s' = -(‖σ s s'‖ : ℂ) := by
      by_cases h0 : σ s s' = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · have n0 : (‖σ s s'‖ : ℂ) ≠ 0 := by simpa using h0
        have e := Complex.conj_mul' (σ s s')
        refine ⟨-(conj (σ s s') / ‖σ s s'‖), ?_, ?_⟩
        · rw [map_neg, map_div₀, Complex.conj_conj, Complex.conj_ofReal, neg_mul_neg, div_mul_div_comm, mul_comm, e]; field_simp
        · rw [neg_mul, div_mul_eq_mul_div, e]; field_simp
    have hc : σ s' s = conj (σ s s') := by have := congrFun (congrFun hσ.herm s') s; rw [conjTranspose_apply] at this; exact this.symm
    -- test operator `|e><e|` with `e = e_s + ...`
    have p := ex_self_nonneg hσ (tst s s' u)
    have e1 : ex σ ((tst s s' u)ᴴ * tst s s' u) =
        σ s s + σ s' s' + (u * σ s s' + conj (u * σ s s')) := by
      have m : ∀ a b, ((tst s s' u)ᴴ * tst s s' u) a b =
          conj (if a = s then u else if a = s' then 1 else 0) * (if b = s then u else if b = s' then 1 else 0) := by
        intro a b; rw [mul_apply, Finset.sum_eq_single s]
        · simp [conjTranspose_apply, tst]
        · intro i _ hi; simp [conjTranspose_apply, tst, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold ex; rw [trace]; simp only [diag_apply]
      have m' : ∀ a, (σ * ((tst s s' u)ᴴ * tst s s' u)) a a = ∑ b, σ a b * (conj (if b = s then u else if b = s' then 1 else 0) * (if a = s then u else if a = s' then 1 else 0)) := fun a => by
        rw [mul_apply]; exact Finset.sum_congr rfl fun b _ => by rw [m]
      simp only [m']
      have two : ∀ F : n → ℂ, (∀ i, i ≠ s → i ≠ s' → F i = 0) → ∑ i, F i = F s + F s' := fun F hF => by
        rw [← Finset.sum_pair h]; exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hF i hi.1 hi.2).symm
      rw [two _ (fun i h1 h2 => by simp [h1, h2]), two _ (fun i h1 h2 => by simp [h1, h2]), two _ (fun i h1 h2 => by simp [h1, h2])]
      simp only [if_true, if_neg (Ne.symm h), map_one, mul_one, one_mul, map_mul, hc]
      linear_combination (σ s s) * hu
    rw [e1, hu2] at p; simp at p; linarith
end
#print axioms meas
#print axioms st_off
end FH.HX
