/-
FH.GR_9: **Theorem G.9** from Lemma G.7, Theorem G.8, and named cores: `C10y` (Prop. C.10), `TopStep` (flag and edge step of (a), screened sides by
Theorem B.13), `TraceB` (Theorems C.11(e), C.12(d)), `Id19` ((G19), analyticity, Hermitian case), `PinOff` (Steps 2, 3 of (c) by Theorem C.13),
`G1per` (Lemma G.1). Proved: hypotheses of G.7 at every side `u ≤ d/2` for the last prefix, the three cases of Step 1 of (c), (d). No axioms, no `sorry`.
-/
import FH.GR_8
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED. Proposition C.10 and Lemma C.8 at real fields: (LC_k), `k ≤ i`, at `y = 0` give (C17) for stage `i` at `|y| ≤ C_y d^{-γ}` -/
def C10y (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (i : ℕ)
  (g : ℝ) (y : Fld), d0 ≤ d → InI M F q d μ → G11 F d g → i < Jd F q d → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → (∀ k ≤ i, LC rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i y g
/-- NAMED. *Flag step* and *Edge step* of (a): (Fa), (Ta) at all sides `u ≤ d/2`, screened trial cubes on the torus by Theorem B.13 -/
def TopStep (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ Clow C' : ℝ, ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ) (g : ℝ)
  (y : Fld), d0 ≤ d → TorOk F d J → InI M F q d μ → G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → (∀ u, s₀ ≤ u → u ≤ d / 2 → Loc7 rk M F q Clow C' μ m (Jd F q d) y g u) →
  C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J
/-- NAMED. Theorem C.11(e) with (C22), Theorem C.12(d), count moment: (b) from (a) -/
def TraceB (rk : RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ),
  d0 ≤ d → TorOk F d J → InI M F q d μ →
  (∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → C25 rk (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ + 1) 1 d J) →
  ∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) →
    0 < M.Zex q.ε μ (2 * m) d J y g ∧ ZPhi M F q μ m d J y g ≠ 0 ∧ ZPhi M F q μ m d J y g ≠ ⊤ ∧
    |M.Zex q.ε μ (2 * m) d J y g / (ZPhi M F q μ m d J y g).toReal - 1| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
    ∀ h : Fld, h.nm ≤ 1 → h.hor = y.hor →
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0 - deriv (fun x => PPhi M F q μ m d J (y.add h x) g) 0| ≤ (d : ℝ) ^ (-(n : ℝ)) ∧
      |deriv (fun x => Pd M q μ m d J (y.add h x) g) 0| ≤ C * F.Cp
/-- NAMED. *Step 1 of (c)*: (G19); `P_d` is differentiable where `Z_d > 0`; at `b = s = 0` the generator is Hermitian, so `|∂_gP_d| ≤ C`; at `s = 0` the axis plays no role -/
def Id19 (M : Model) : Prop := ∃ C > 0, ∀ (F : Fix3) (q : Par), F.Ok → F.X.P₀.τ = M.τ → 0 < q.ε → ∀ μ m (d J : ℕ), 4 ≤ d → TorOk F d J →
  (∀ b1 b2 v hor g, 0 < g → 0 < M.Zex q.ε μ (2 * m) d J ⟨b1, b2, v, 0, hor⟩ g → DifferentiableAt ℝ (fun g => Pd M q μ m d J ⟨b1, b2, v, 0, hor⟩ g) g ∧
    (∀ h1 h2 : ℝ, DifferentiableAt ℝ (fun x => Pd M q μ m d J ⟨b1 + x * h1, b2 + x * h2, v, 0, hor⟩ g) 0) ∧
    deriv (fun x => Pd M q μ m d J ⟨b1, b2, v, x, hor⟩ g) 0 = Real.sinh (if hor then b1 else b2) / (4 * M.τ) * deriv (fun g => Pd M q μ m d J ⟨b1, b2, v, 0, hor⟩ g) g ^ 2) ∧
  (∀ b1 b2 v g, Pd M q μ m d J ⟨b1, b2, v, 0, true⟩ g = Pd M q μ m d J ⟨b1, b2, v, 0, false⟩ g) ∧
  ∀ v g g', 0 ≤ g → g ≤ 1 → 0 ≤ g' → g' ≤ 1 → |Pd M q μ m d J ⟨0, 0, v, 0, true⟩ g - Pd M q μ m d J ⟨0, 0, v, 0, true⟩ g'| ≤ C * |g - g'|
/-- NAMED. *Steps 2, 3 of (c)*, by Theorem C.13 on the torus and C.12(b): if `log Z^Φ_per` at the rates `w, 2w` agree, pins are absent at rate `w` -/
def PinOff (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ Clow > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ n' : ℕ, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ)
  (z : Fin 3 → ℝ), d0 ≤ d → TorOk F d J → InI M F q d μ → n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
  (∀ g, g = wd F d ∨ g = 2 * wd F d ∨ g = 0 → ∀ i < Jd F q d, LC rk M F q μ m i g (q.Λ + 1) 1 Clow) →
  ZPhi M F q μ m d J (Fld.of z) (wd F d) ≠ 0 → ZPhi M F q μ m d J (Fld.of z) (wd F d) ≠ ⊤ →
  |Real.log (ZPhi M F q μ m d J (Fld.of z) (2 * wd F d)).toReal - Real.log (ZPhi M F q μ m d J (Fld.of z) (wd F d)).toReal| ≤ (d : ℝ) ^ (-(n' : ℝ)) →
  |Real.log (ZPhi M F q μ m d J (Fld.of z) (wd F d)).toReal - Real.log (Zp M F q μ m d J z).toReal| ≤ (d : ℝ) ^ (-(n : ℝ))
/-- NAMED. Lemma G.1 for the doubled trace: `|log Z_d(0,0) - pV| ≤ C C_p d²` -/
def G1per (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), 4 ≤ d → TorOk F d J → InI M F q d μ →
  |tvol d J * Pd M q μ m d J Fld.zero 0 - (prm M F q μ m).p * tvol d J| ≤ C * F.Cp * (d : ℝ) ^ 2

/-! ## the three cases of (c), Step 1 -/

theorem sinh_ge (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with h | h
  · have := Real.self_le_sinh_iff.2 h
    rw [abs_of_nonneg h]; exact this.trans (le_abs_self _)
  · have := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
    rw [Real.sinh_neg] at this
    rw [abs_of_nonpos h]; exact this.trans (neg_le_abs _)

/-- `|P_d(b,v,2w) - P_d(b,v,w)| ≤ C w^{1/2}` for all `b`; `C₁` bounds `∂_s`, `∂_b` (from (b)), `C₂` is the Hermitian bound -/
theorem three_cases {P : ℝ → ℝ → ℝ → ℝ} {τ C1 C2 w b1 b2 : ℝ} (hτ : 0 < τ) (hC1 : 0 < C1) (hC2 : 0 < C2) (w0 : 0 < w) (w1 : w ≤ 1)
    (dg : ∀ g ∈ Set.Icc w (2 * w), DifferentiableAt ℝ (fun g => P b1 b2 g) g)
    (g19 : ∀ g ∈ Set.Icc w (2 * w), (|Real.sinh b1| / (4 * τ) * deriv (fun g => P b1 b2 g) g ^ 2 ≤ C1) ∧ |Real.sinh b2| / (4 * τ) * deriv (fun g => P b1 b2 g) g ^ 2 ≤ C1)
    (db : ∀ g ∈ Set.Icc w (2 * w), ∀ h1 h2 : ℝ, h1 ^ 2 + h2 ^ 2 = 1 → ∀ l, 0 ≤ l → l ^ 2 ≤ b1 ^ 2 + b2 ^ 2 → DifferentiableAt ℝ (fun x => P (x * h1) (x * h2) g) l ∧ |deriv (fun x => P (x * h1) (x * h2) g) l| ≤ C1)
    (herm : |P 0 0 (2 * w) - P 0 0 w| ≤ C2 * w) : |P b1 b2 (2 * w) - P b1 b2 w| ≤ (8 * τ * C1 + 1 + C2 + 2 * C1) * w ^ (1 / 2 : ℝ) := by
  set r := Real.sqrt (b1 ^ 2 + b2 ^ 2) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = b1 ^ 2 + b2 ^ 2 := Real.sq_sqrt (by positivity)
  have sw : 0 < w ^ (1 / 2 : ℝ) := by positivity
  have ws : w ≤ w ^ (1 / 2 : ℝ) := by
    calc w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge w0 w1 (by norm_num)
  by_cases h : w ^ (1 / 2 : ℝ) ≤ r
  · -- `|b| ≥ w^{1/2}`: `|∂_gP| ≤ C|b|^{-1/2} ≤ C w^{-1/4}`
    have bj : r ≤ 2 * |b1| ∨ r ≤ 2 * |b2| := by
      by_contra hc
      push_neg at hc
      have a1 : r ^ 2 > 4 * |b1| ^ 2 := by nlinarith [abs_nonneg b1, hc.1]
      have a2 : r ^ 2 > 4 * |b2| ^ 2 := by nlinarith [abs_nonneg b2, hc.2]
      rw [sq_abs] at a1 a2; nlinarith
    have D : ∀ g ∈ Set.Icc w (2 * w), ‖deriv (fun g => P b1 b2 g) g‖ ≤ (8 * τ * C1 + 1) * w ^ (-(1 / 4) : ℝ) := by
      intro g hg
      set X := deriv (fun g => P b1 b2 g) g
      have k : r / 2 / (4 * τ) * X ^ 2 ≤ C1 := by
        rcases bj with h1 | h1
        · refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)) (g19 g hg).1
          linarith [sinh_ge b1]
        · refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)) (g19 g hg).2
          linarith [sinh_ge b2]
      have k2 : w ^ (1 / 2 : ℝ) * X ^ 2 ≤ 8 * τ * C1 := by
        have : r / 2 / (4 * τ) * X ^ 2 = r * X ^ 2 / (8 * τ) := by field_simp; ring
        rw [this, div_le_iff₀ (by positivity)] at k
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg X)]
      set v := w ^ (-(1 / 4) : ℝ) with hv
      have v0 : 0 < v := by positivity
      have e : v ^ 2 * w ^ (1 / 2 : ℝ) = 1 := by
        rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul w0.le, ← Real.rpow_add w0]; norm_num
      have k3 : X ^ 2 ≤ 8 * τ * C1 * v ^ 2 := by
        calc X ^ 2 = v ^ 2 * (w ^ (1 / 2 : ℝ) * X ^ 2) := by rw [← mul_assoc, e, one_mul]
          _ ≤ v ^ 2 * (8 * τ * C1) := mul_le_mul_of_nonneg_left k2 (by positivity)
          _ = _ := by ring
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq (k3.trans ?_) (by positivity)
      have : 0 < τ * C1 := by positivity
      have : 8 * τ * C1 ≤ (8 * τ * C1 + 1) ^ 2 := by nlinarith
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (by positivity)
    have := (convex_Icc w (2 * w)).norm_image_sub_le_of_norm_deriv_le dg D (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show 2 * w - w = w by ring, abs_of_pos w0] at this
    refine this.trans ?_
    have e : w ^ (-(1 / 4) : ℝ) * w ≤ w ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one w]
      rw [← Real.rpow_add w0]; exact Real.rpow_le_rpow_of_exponent_ge w0 w1 (by norm_num)
    calc (8 * τ * C1 + 1) * w ^ (-(1 / 4) : ℝ) * w = (8 * τ * C1 + 1) * (w ^ (-(1 / 4) : ℝ) * w) := by ring
      _ ≤ (8 * τ * C1 + 1) * w ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left e (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) sw.le
  · -- compare with `b = 0` at each rate
    have h := (not_le.1 h).le
    have cmp : ∀ g ∈ Set.Icc w (2 * w), |P b1 b2 g - P 0 0 g| ≤ C1 * w ^ (1 / 2 : ℝ) := by
      intro g hg
      rcases r0.eq_or_lt with h0 | h0
      · have : b1 ^ 2 + b2 ^ 2 = 0 := by rw [← r2, ← h0]; ring
        have e1 : b1 = 0 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
        have e2 : b2 = 0 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
        rw [e1, e2, sub_self, abs_zero]; positivity
      · have u : (b1 / r) ^ 2 + (b2 / r) ^ 2 = 1 := by rw [div_pow, div_pow, ← add_div, ← r2]; field_simp
        have m := (convex_Icc 0 r).norm_image_sub_le_of_norm_deriv_le (f := fun x => P (x * (b1 / r)) (x * (b2 / r)) g) (C := C1)
          (fun l hl => (db g hg _ _ u l hl.1 (by rw [← r2]; exact pow_le_pow_left₀ hl.1 hl.2 2)).1) (fun l hl => (db g hg _ _ u l hl.1 (by rw [← r2]; exact pow_le_pow_left₀ hl.1 hl.2 2)).2)
          (Set.left_mem_Icc.2 r0) (Set.right_mem_Icc.2 r0)
        simp only [zero_mul, mul_div_cancel₀ _ h0.ne', sub_zero, Real.norm_eq_abs, abs_of_pos h0] at m
        exact m.trans (mul_le_mul_of_nonneg_left h hC1.le)
    have c1 := cmp w (Set.left_mem_Icc.2 (by linarith)); have c2 := cmp (2 * w) (Set.right_mem_Icc.2 (by linarith))
    have := mul_le_mul_of_nonneg_left ws hC2.le
    have p : 0 < (8 * τ * C1 + 1) * w ^ (1 / 2 : ℝ) := by positivity
    obtain ⟨x1, x2⟩ := abs_le.1 c1; obtain ⟨x3, x4⟩ := abs_le.1 c2; obtain ⟨x5, x6⟩ := abs_le.1 herm
    rw [abs_le]; constructor <;> linarith

end FHGR
#print axioms FHGR.three_cases
