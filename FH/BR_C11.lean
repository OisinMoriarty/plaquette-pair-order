/-
FH.BR_C11: **the induction of Theorem C.11(a), (b) (l. 1250)**: from C.5 (with the clause of `CutR`), C.8 and C.10 as named assumptions, and C.6 (proved), the
family and the potential stay in class for all stages `j ≤ J(D)` and the representation (C5) is kept. "Periods `≥ 200 R_j` for `j < J(D)`" is derived from
`per ≥ c_per D`, with a threshold of `R₀` that depends on `c_per` (not in the list of constants of C.4). Not derived here: (C21) and (e). 
-/
import FH.BR_C6
import FH.BR_PM
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.C Classical

/-- **C.5, corrected**: `C_5` with the clause that `w^{out}` is a function of the exterior record -/
def C_5R : Prop := ∀ (c : Cst) (C₅ : ℝ), c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ) agree, Mod M g agree c C₅ R₀ → CutR M g →
  ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start agree c R₀ j U F → ∀ y : Fld, ‖y‖ ≤ c.del R₀ (j + 1) →
    (∀ Q e, c.Rj R₀ j ≤ M.side Q → M.side Q ≤ 2 * c.Rj R₀ j → M.adm g Q e → M.plain Q e → Dint (g := g) U y Q e ≠ 0) →
    let s := (U.add (Vpot U F (c.Rj R₀ j) (2 ^ j) j), newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j))
    Zrep U F y = Zrep s.1 s.2 y

/-- `(log(2+D))^M` against `D`: threshold -/
theorem log_pow_le (m : ℝ) (hm : 0 < m) {κ : ℝ} (hκ : 0 < κ) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → 1 ≤ D → 200 * Real.log (2 + D) ^ m ≤ κ * D := by
  -- `log x ≤ a x^{1/a}`-type bound with exponent `1/(2m)`: `log x ≤ 2m·x^{1/(2m)}`, so `(log x)^m ≤ (2m)^m x^{1/2}`
  refine ⟨3 * (200 * (2 * m) ^ m / κ) ^ 2, fun D hD h1 => ?_⟩
  have x0 : 0 < 2 + D := by linarith
  have hl : Real.log (2 + D) ≤ 2 * m * (2 + D) ^ (1 / (2 * m)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 + D) ^ (1 / (2 * m)) by positivity)
    rw [Real.log_rpow x0] at h
    have h2 : Real.log (2 + D) = 2 * m * (1 / (2 * m) * Real.log (2 + D)) := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hl0 : 0 ≤ Real.log (2 + D) := Real.log_nonneg (by linarith)
  have h3 : Real.log (2 + D) ^ m ≤ (2 * m) ^ m * Real.sqrt (2 + D) := by
    calc _ ≤ (2 * m * (2 + D) ^ (1 / (2 * m))) ^ m := Real.rpow_le_rpow hl0 hl hm.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul x0.le, Real.sqrt_eq_rpow]; congr 2; field_simp
  have h4 : Real.sqrt (2 + D) ≤ Real.sqrt (3 * D) := Real.sqrt_le_sqrt (by linarith)
  set a := 200 * (2 * m) ^ m / κ
  have a0 : 0 ≤ a := by positivity
  have h5 : a * Real.sqrt (3 * D) ≤ D := by
    have : Real.sqrt (3 * D) ^ 2 = 3 * D := Real.sq_sqrt (by linarith)
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, this]; nlinarith [sq_nonneg a]
  calc 200 * Real.log (2 + D) ^ m ≤ 200 * ((2 * m) ^ m * Real.sqrt (3 * D)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (by norm_num)
    _ = κ * (a * Real.sqrt (3 * D)) := by simp only [a]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hκ.le

/-- what is known at the start of stage `j`, without the period and (LC) -/
structure Pre {M : PM} {g : ℝ} (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  lab : ∀ a, (F.lab a).Ok agree c.κ (c.del R₀ j) ∧ C10 c R₀ j (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1

theorem del_anti {c : Cst} (hc : c.Ok) {R₀ : ℝ} (hR : 1 ≤ R₀) (j : ℕ) : c.del R₀ (j + 1) ≤ c.del R₀ j := by
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have r1 : ∀ i, 1 ≤ c.Rj R₀ i := fun i => one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hϱ)
  cases j with
  | zero => exact (div_le_self hc.s.1.le (one_le_pow₀ (r1 0))).trans hc.s.2.1
  | succ j =>
    refine div_le_div_of_nonneg_left hc.s.1.le (by have := r1 j; positivity) (pow_le_pow_left₀ (by linarith [r1 j]) ?_ 10)
    unfold Cst.Rj; rw [pow_succ, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hϱ

/-- **C.11(a), (b)** as far as the induction goes. `C₄₀ ≤ c.C4`: threshold of C.10 for the constant of (C18), not a hypothesis of `C_11_abe`. -/
theorem C_11_ab (h5 : C_5R) (h8 : C_8) (h10 : C_10) : ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ Cr cper : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → 0 < cper → 0 < c.Mt →
    ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ) agree winds Zex (F₀ : Fam M g) (D : ℝ), 1 ≤ D → cper * D ≤ M.per → Mod M g agree c C₅ R₀ → CutR M g →
      Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀ → let J := c.J R₀ D
      (∀ j < J, LC M g (c.Rj R₀ j) (stage c R₀ F₀ j).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
      ∀ j ≤ J, Pre agree c R₀ j (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2 ∧
        ∀ y : Fld, ‖y‖ ≤ c.del R₀ j → Zex y = Zrep (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2 y := by
  intro Cv hCv
  obtain ⟨C₄₀, h10⟩ := h10 Cv hCv
  refine ⟨C₄₀, ?_⟩
  intro c C₅ Cr cper hc hv h4 hcp hMt
  obtain ⟨a1, h5⟩ := h5 c C₅ hc
  obtain ⟨a2, h6⟩ := C_6_holds c hc
  obtain ⟨a3, h8⟩ := h8 c C₅ hc
  obtain ⟨a4, h10⟩ := h10 c C₅ hc hv h4
  obtain ⟨D₁, hD₁⟩ := log_pow_le c.Mt hMt hcp
  refine ⟨max 1 (max a1 (max a2 (max a3 (max a4 (max (200 * Cr) (Real.log (2 + max 1 D₁) ^ c.Mt + 1)))))), ?_⟩
  intro R₀ hR M g agree winds Zex F₀ D hD hper hM hcut hI J hLC
  simp only [max_le_iff] at hR
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hR
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  -- periods
  have per : ∀ j < J, 200 * c.Rj R₀ j ≤ M.per := by
    intro j hj
    have hj' : c.Rj R₀ j ≤ Real.log (2 + D) ^ c.Mt := by
      by_contra h
      exact absurd (Nat.sInf_le (show j ∈ {j | Real.log (2 + D) ^ c.Mt < c.Rj R₀ j} from not_le.1 h)) (not_le.2 hj)
    have hDD : D₁ ≤ D := by
      by_contra h
      have h1 : R₀ ≤ c.Rj R₀ j := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hϱ)
      have h2 : Real.log (2 + D) ^ c.Mt ≤ Real.log (2 + max 1 D₁) ^ c.Mt :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith [le_max_right 1 D₁, not_le.1 h])) hMt.le
      linarith
    exact (mul_le_mul_of_nonneg_left hj' (by norm_num)).trans ((hD₁ D hDD hD).trans hper)
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨fun a => ⟨hI.ok a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), hI.B⟩, hI.rep⟩
    have hs := hI.size a
    have m1 : (1 : ℝ) ≤ (F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
    have d0 := diam_nonneg (F₀.lab a).S
    have c0 : (0 : ℝ) ≤ (F₀.lab a).S.card := Nat.cast_nonneg _
    haveI := hI.flag a
    show C10 c R₀ 0 (F₀.lab a)
    unfold C10; rw [e0]
    have hCr : Cr * (F₀.lab a).m ≤ 1 / 200 * R₀ * (F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
    refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
    · rw [pow_zero, div_one]; linarith
    · rw [pow_zero, div_one]; nlinarith
    · rw [show (F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
  | succ j ih =>
    intro hj
    obtain ⟨p, rep⟩ := ih (by omega)
    set U := (stage c R₀ F₀ j).1
    set F := (stage c R₀ F₀ j).2
    have st : Start agree c R₀ j U F := ⟨per j (by omega), hLC j (by omega), p.lab, p.pot, p.c17, p.B⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h10 R₀ r5 M g agree hM j U F st
    have g6 := (h6 R₀ r3 M g agree C₅ hM j U F (c.eps R₀ j) st.per (fun a => (p.lab a).1) fun a => (p.lab a).2).1
    refine ⟨⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5⟩, fun y hy => ?_⟩
    rw [rep y (hy.trans (del_anti hc r1 j))]
    refine h5 R₀ r2 M g agree hM hcut j U F st y hy fun Q e q1 q2 ha hpl h0 => ?_
    have := (h8 R₀ r4 M g agree hM j U F st).1 Q e q1 q2 ha hpl y hy
    rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; norm_num at this

#print axioms log_pow_le
#print axioms C_11_ab
end FH.BR
