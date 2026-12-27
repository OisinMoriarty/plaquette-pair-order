/-
FH.O_Exponents: Lemma 0.2 and Appendix 2 of the working text.md, proved outright for real numbers.
Lines 78-96 (Lemma 0.2), 4078-4087 (Appendix 2). 
The exponents are given by the formulas of Lemma 0.2. `x = min(η₀, 1/10)/2`, `0 < η₀ ≤ 1`.
Nothing is assumed: `Exps.mk η₀` is a function of η₀ only.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace FH.O

/-- `x = ½ min{η₀, 1/10}` (line 78). -/
def xOf (η₀ : ℝ) : ℝ := (min η₀ (1/10)) / 2

/-! The exponents as functions of `x` (display after line 78). -/
def γ (x : ℝ) : ℝ := (1 - x) / 2
def p₁ (x : ℝ) : ℝ := 1 - x
def θ₁ (x : ℝ) : ℝ := x / 20
def ξ₁ (x : ℝ) : ℝ := x / (20 * (1 - x))
def κ₁ (_x : ℝ) : ℝ := 5 / 12
def ζ (x : ℝ) : ℝ := 1 - x / 40
def ϖ (x : ℝ) : ℝ := x * ξ₁ x / 2
def κd (x : ℝ) : ℝ := ϖ x / 40
def σ (x : ℝ) : ℝ := κd x / 100
def δ (x : ℝ) : ℝ := σ x / 8
def γ' (x : ℝ) : ℝ := (1 - 20 * σ x) / 2
def κs (x : ℝ) : ℝ := σ x / 20
def δμ (x : ℝ) : ℝ := γ x / 2
def A (x : ℝ) : ℝ := 5 / γ x
/-- `ζ' = 1 - 14σ` of Lemma D.10 (line 4080). -/
def ζ' (x : ℝ) : ℝ := 1 - 14 * σ x

theorem xOf_pos {η₀ : ℝ} (h : 0 < η₀) : 0 < xOf η₀ := by
  unfold xOf; have : 0 < min η₀ (1/10) := lt_min h (by norm_num); linarith
theorem xOf_le {η₀ : ℝ} : xOf η₀ ≤ 1/20 := by
  unfold xOf; have := min_le_right η₀ (1/10); linarith
theorem xOf_le_half {η₀ : ℝ} : xOf η₀ ≤ η₀ / 2 := by
  unfold xOf; have := min_le_left η₀ (1/10); linarith

/-- The facts from which every inequality follows: with `y = ξ₁`, `s = σ`:
`y(1-x) = x/20`, hence `x/20 < y ≤ x/19`, and `s = x y / 8000`. -/
structure Core (x y s : ℝ) : Prop where
  x0 : 0 < x
  x1 : x ≤ 1/20
  y0 : x / 20 < y
  y1 : y ≤ x / 19
  yx : y * (1 - x) = x / 20
  s0 : 0 < s
  sxy : 8000 * s = x * y
  s1 : 160000 * s ≤ y       -- since x ≤ 1/20
  s2 : 3040000 * s ≤ x      -- since y ≤ x/19, x ≤ 1/20

theorem core {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1/20) : Core x (ξ₁ x) (σ x) := by
  have hd : 0 < 1 - x := by linarith
  have yx : ξ₁ x * (1 - x) = x / 20 := by unfold ξ₁; field_simp
  have ypos : 0 < ξ₁ x := by unfold ξ₁; positivity
  have y0 : x / 20 < ξ₁ x := by nlinarith
  have y1 : ξ₁ x ≤ x / 19 := by nlinarith
  have sxy : 8000 * σ x = x * ξ₁ x := by unfold σ κd ϖ; ring
  have hp : 0 < x * ξ₁ x := mul_pos h0 ypos
  have s1 : 160000 * σ x ≤ ξ₁ x := by nlinarith
  exact ⟨h0, h1, y0, y1, yx, by linarith, sxy, s1, by linarith⟩

theorem ϖ_eq (x : ℝ) : ϖ x = 4000 * σ x := by unfold σ κd; ring
theorem κd_eq (x : ℝ) : κd x = 100 * σ x := by unfold σ; ring

/-- The inequalities of Appendix 2, in the order printed (line 4082); a printed repetition is kept only once.
Then the loop
of line 4080 and the four extra conditions of line 4084. Division is real division. -/
structure Appendix2 (η₀ x : ℝ) : Prop where
  a1 : γ x < γ' x ∧ γ' x < 1/2
  a2 : 1 - γ x < ζ x ∧ ζ x < 1
  a3 : 2/3 < ζ x
  a4 : 2 + 6 * σ x < 3 - 2 * γ x
  a5 : 3 * σ x < 1 - γ x
  a6 : (3 - 2 * θ₁ x) - 1 - 2 * ζ x + 3 * δ x < 0
  a7 : 2 + 5 * σ x < 3 * ζ x
  a8 : ζ x - 1 + 3 * δ x < -10 * σ x
  a9 : 2 + 5 * σ x < (3 - 2 * γ x) - 10 * σ x
  a10 : 2 * δ x < σ x
  a11 : 2 + 2 * σ x < (3 - 2 * γ x) - δ x
  a12 : 2 * (γ x + δ x) < 1 - σ x
  a13 : γ x / (1 - γ x) < p₁ x ∧ p₁ x < 1
  a14 : 0 < θ₁ x ∧ θ₁ x < γ x
  a15 : 3 * θ₁ x + ξ₁ x < 1
  a16 : 2 + 3 * σ x + ξ₁ x < 3 - 2 * θ₁ x
  a17 : 2 + 7 * σ x < 3 - 2 * θ₁ x
  a18 : 0 < ϖ x ∧ ϖ x < x
  a19 : ϖ x < (1 - p₁ x) * ξ₁ x
  a20 : κd x < ϖ x / 20
  a21 : σ x < ϖ x / 50
  a22 : 5 * σ x < ϖ x - 2 * κd x
  a23 : δ x < κd x / 4
  a24 : 4 * δ x < κd x
  a25 : 2 + σ x < 3 - 2 * θ₁ x
  a26 : 3 + σ x < 6 - 4 * γ x
  a27 : 4 * γ x ^ 2 / (3 * p₁ x) < κ₁ x ∧ κ₁ x < γ x / p₁ x
  a28 : ξ₁ x < κ₁ x
  a29 : γ x + δ x < (1 - σ x) / 2
  a30 : κ₁ x * p₁ x + δ x < γ x
  a31 : 4 * δ x < ξ₁ x
  a32 : κ₁ x < 1 - γ x
  a33 : 3 - 3 * κ₁ x * p₁ x / (2 * γ x) < 3 - 2 * γ x
  a34 : κ₁ x * (1 + p₁ x) < 1
  a35 : θ₁ x < κ₁ x * p₁ x ∧ κ₁ x * p₁ x < γ x
  a36 : γ x < p₁ x * (1 - γ x)
  a37 : ξ₁ x < 1 - γ x
  a38 : 4 * κs x / ξ₁ x < γ x
  a39 : 0 < κs x ∧ κs x < σ x / 10
  a40 : κs x < ξ₁ x * γ x / 100
  a41 : 2 + κs x < 3 - 2 * γ x
  a42 : 2 + 5 * σ x < 2 + 20 * σ x - 9 * σ x
  a43 : ζ' x - 1 + 3 * δ x < -9 * σ x
  a44 : 1 + 20 * σ x + 3 * δ x < 2 * ζ' x
  a45 : 2 + 5 * σ x < 3 * ζ' x
  a46 : 20 * σ x < x
  a47 : δ x < ξ₁ x
  a48 : 2 + 3 * σ x + δ x < 3 - 2 * γ x
  a49 : 0 < δμ x ∧ δμ x < γ x
  a50 : 1 < A x * (γ x - δμ x)
  a51 : 1 < A x * (1/2 - δμ x)
  a52 : 3 + 7 * σ x < 4
  a53 : 50 * σ x < κd x
  a54 : 50 * σ x < θ₁ x
  a55 : 50 * σ x < ξ₁ x
  a56 : 50 * σ x < 3 * ζ x - 2
  a57 : 50 * σ x < 1 - ζ x
  a58 : 50 * σ x < x
  a59 : θ₁ x < p₁ x * κ₁ x
  a60 : ξ₁ x + θ₁ x < 1
  a61 : 20 * σ x < 1 - 2 * γ x
  a62 : 2 + 20 * σ x - 1 + 3 * δ x < 2 * ζ' x
  a63 : 2 + 5 * σ x < 2 + 11 * σ x
  a64 : 2 + 7 * σ x < 2 + 20 * σ x
  a65 : 6 * σ x < 20 * σ x ∧ 6 * σ x < 9 * σ x
  a66 : ζ' x + σ x < 1
  a67 : ζ x + σ x < 1
  a68 : 2 < 3 - 2 * γ x - 10 * σ x
  a69 : 2 + 20 * σ x < 3 - 2 * γ x
  a70 : σ x < 1 - 2 * γ x
  a71 : ξ₁ x + 3 * σ x + 2 * θ₁ x < 1
  a72 : 7 * σ x + 2 * θ₁ x < 1
  a73 : κs x < κ₁ x ∧ κs x < ξ₁ x ∧ κs x < σ x
  a74 : 2 * γ' x < 1
  a75 : 2 + 49 * σ x < 3 - 2 * γ x - δ x
  a76 : 2 + σ x < 3 - 2 * γ x
  a77 : ξ₁ x < 1
  a78 : 3 * κs x / ξ₁ x < γ x
  a79 : 2 < (1 - σ x) / (γ x + δ x)
  a80 : 2 < 1 / (γ x + δ x)
  /-- the loop of line 4080: `β = 3-2γ` and `β = 3-2θ₁` -/
  loop : ∀ β, (β = 3 - 2 * γ x ∨ β = 3 - 2 * θ₁ x) →
    50 * σ x < β - 2 ∧ 50 * σ x < 1 - ζ x ∧ 50 * σ x < 3 * ζ x - 2 ∧ 50 * σ x < 2 * ζ x - β + 1
  /-- line 4084 -/
  e1 : γ x < 1 - 3 * σ x
  e2 : δ x < γ x
  e3 : 3 < 6 - 4 * γ x
  e4 : 0 < 2 * γ x - 1 + η₀

/-- The special display of Lemma 0.2 (last display, line 90). -/
structure Display02 (η₀ x : ℝ) : Prop where
  d1 : (1 - η₀) / 2 < γ x ∧ γ x < γ' x ∧ γ' x < 1/2
  d2 : 2 + 2 * σ x < 3 - 2 * γ x - δ x
  d3 : 50 * σ x < min (1 - 2 * γ x) (min (1 - ζ x) (min (3 * ζ x - 2)
        (min (2 * ζ x - 2 + 2 * γ x) (min (θ₁ x) (min (ξ₁ x) (κd x))))))
  d4 : 2 + 3 * σ x + ξ₁ x < 3 - 2 * θ₁ x

/-- Conditions used in the text but not printed in Appendix 2 (found by a search of Parts B-H); all hold.
`θ₁ = p₁ξ₁` makes (B6) continuous at `H = s^ξ₁` and is used in (F20) and in F.21. -/
structure Extra (x : ℝ) : Prop where
  x1 : θ₁ x = p₁ x * ξ₁ x                                 -- (B6), 3744, 3862
  x2 : ζ x = 1 - θ₁ x / 2                                 -- (F2)
  x3 : δ x < 2 * θ₁ x                                     -- 3712, 3723
  x4 : 3 * δ x < θ₁ x                                     -- 3825
  x5 : 3 * δ x + (3 - 2 * θ₁ x) - 1 < 2 + σ x             -- 3823, screened test 4
  x6 : 2 * σ x < ϖ x - κd x                               -- 3758, small cells at the ends
  x7 : δ x < κd x / 2                                     -- 3754
  x8 : ϖ x ≤ 1 - 2 * γ x ∧ ϖ x ≤ ξ₁ x - θ₁ x              -- (F20), regular and band
  x9 : κs x < ξ₁ x ∧ κs x < κ₁ x                          -- (G30)
  x10 : 2 + 3 * σ x - γ x < 2 + σ x                       -- crossing tilt in (J3)
  x11 : 1 + δ x ≤ 3 - 2 * γ x                             -- 3714, CD log D ≤ C D^δ T/D (exponents)
  x12 : A x = 10 / (1 - x)                                -- §0.5
  x14 : σ x < 1 ∧ 0 < σ x ∧ 0 < ξ₁ x ∧ 0 < κd x ∧ 0 < δ x -- signs
  x15 : ξ₁ x * p₁ x / γ x < 1                             -- F.21: w^ξ₁ < R^κ₁ for w ≤ R^{κ₁p₁/γ}

variable {x η₀ : ℝ}

set_option maxHeartbeats 1000000 in
theorem appendix2 (h0 : 0 < x) (h1 : x ≤ 1/20) (hη : x ≤ η₀ / 2) : Appendix2 η₀ x := by
  obtain ⟨c0, c1, y0, y1, yx, s0, sxy, s1, s2⟩ := core h0 h1
  have hϖ := ϖ_eq x
  have hκ := κd_eq x
  set y := ξ₁ x with hy
  set s := σ x with hs
  have hδ : δ x = s / 8 := rfl
  have hγ : γ x = (1 - x) / 2 := rfl
  have hγ' : γ' x = (1 - 20 * s) / 2 := rfl
  have hks : κs x = s / 20 := rfl
  have hz' : ζ' x = 1 - 14 * s := rfl
  have hz : ζ x = 1 - x / 40 := rfl
  have hp : p₁ x = 1 - x := rfl
  have ht : θ₁ x = x / 20 := rfl
  have hk1 : κ₁ x = 5 / 12 := rfl
  have hdm : δμ x = (1 - x) / 4 := by unfold δμ; rw [hγ]; ring
  have hA : A x = 10 / (1 - x) := by unfold A; rw [hγ]; field_simp; norm_num
  have d1 : 0 < 1 - x := by linarith
  have ypos : 0 < y := by linarith
  constructor <;> (try simp only [hϖ, hκ, hδ, hγ, hγ', hks, hz', hz, hp, ht, hk1, hdm, hA])
  case a13 => constructor
              · rw [div_lt_iff₀ (by linarith)]; nlinarith
              · linarith
  case a19 => nlinarith
  case a27 => constructor
              · rw [div_lt_iff₀ (by linarith)]; nlinarith
              · rw [lt_div_iff₀ (by linarith)]; linarith
  case a33 =>
    have : 2 * ((1 - x) / 2) < 3 * (5 / 12) * (1 - x) / (2 * ((1 - x) / 2)) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  case a36 => nlinarith
  case a38 => rw [div_lt_iff₀ ypos]; nlinarith
  case a78 => rw [div_lt_iff₀ ypos]; nlinarith
  case a40 => nlinarith
  case a50 => rw [div_mul_eq_mul_div, lt_div_iff₀ d1]; linarith
  case a51 => rw [div_mul_eq_mul_div, lt_div_iff₀ d1]; linarith
  case a79 => rw [lt_div_iff₀ (by linarith)]; linarith
  case a80 => rw [lt_div_iff₀ (by linarith)]; linarith
  case loop => rintro β (rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  all_goals first
    | linarith
    | (constructor <;> linarith)
    | (refine ⟨?_, ?_, ?_⟩ <;> linarith)

theorem display02 (h0 : 0 < x) (h1 : x ≤ 1/20) (hη : x ≤ η₀ / 2) : Display02 η₀ x := by
  obtain ⟨c0, c1, y0, y1, yx, s0, sxy, s1, s2⟩ := core h0 h1
  have hκ := κd_eq x
  have hδ : δ x = σ x / 8 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold γ; linarith
  · unfold γ γ'; linarith
  · unfold γ'; linarith
  · unfold γ; linarith
  · simp only [lt_min_iff, hκ]; unfold γ ζ θ₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · unfold θ₁; linarith

theorem extra (h0 : 0 < x) (h1 : x ≤ 1/20) : Extra x := by
  obtain ⟨c0, c1, y0, y1, yx, s0, sxy, s1, s2⟩ := core h0 h1
  have hκ := κd_eq x
  have hϖ := ϖ_eq x
  have hδ : δ x = σ x / 8 := rfl
  have hks : κs x = σ x / 20 := rfl
  have d1 : 0 < 1 - x := by linarith
  constructor
  · unfold θ₁ p₁; linarith
  · unfold ζ θ₁; ring
  · unfold θ₁; linarith
  · unfold θ₁; linarith
  · unfold θ₁; linarith
  · linarith
  · linarith
  · unfold γ θ₁; constructor
    · linarith
    · nlinarith
  · unfold κ₁; constructor <;> linarith
  · unfold γ; linarith
  · unfold γ; linarith
  · unfold A γ; field_simp; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · unfold p₁ γ; rw [div_lt_one (by linarith)]; linarith

/-- **Lemma 0.2**: for every `η₀ ∈ (0,1]` the choice satisfies everything listed. -/
theorem lemma_0_2 {η₀ : ℝ} (h : 0 < η₀) :
    0 < xOf η₀ ∧ xOf η₀ ≤ 1/20 ∧ Appendix2 η₀ (xOf η₀) ∧ Display02 η₀ (xOf η₀) ∧ Extra (xOf η₀) :=
  ⟨xOf_pos h, xOf_le, appendix2 (xOf_pos h) xOf_le xOf_le_half,
    display02 (xOf_pos h) xOf_le xOf_le_half, extra (xOf_pos h) xOf_le⟩

#print axioms lemma_0_2
end FH.O
