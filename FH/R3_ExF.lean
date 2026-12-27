/-
FH.R3_ExF: **the field `exF` of FH.R3_Gen, FH.R3_All is PROVED for the class `Item3` = "`Fix3.Ok`"** (0.8, item 3 with Lemma 0.2): `η₀`, exponents, `d`, `K`, `C_adm` can be chosen in the order of the text,
for every `C₁, A, C_bare, C_σ`, every threshold for `K` and every function `Cad`. So `exF` is consistent, and `Fix3.Ok` has members beyond any threshold. `Item3` stays a datum of `Assumed`
(other fields may need a smaller class). No axioms, no `sorry`.
-/
import FH.R3_Gen
import FH.R3_Ex
import FH.O_Exponents
open Filter Topology
noncomputable section
namespace FH.R3
open FH

/-- the list of constants with exponents of Lemma 0.2 at `x`, `d = 2^{-m}`, `K = 2^k` -/
def Fx (τ : ℝ) (hτ : 0 < τ) (η₀ x C1 Ca : ℝ) (m k : ℕ) : FHG.Fix3 :=
  ⟨⟨{ τ := τ, μ := 0, ν := 1, p := 1, γ := (1 - x) / 2, σ := x * (x / 20 / (1 - x)) / 8000, ζ := 1 - x / 40, θ₁ := x / 20, p₁ := 1 - x, ε₀ := 0, h₀ := 1 / 400, C₀ := 1, B := 2 ^ 20, K := 2 ^ k, hτ := hτ },
    η₀, 5 / 12, x * (x / 20 / (1 - x)) / 80, x * (x / 20 / (1 - x)) / 2, (1 / 2) ^ m, min (8 * (1 / 2) ^ m) (1 / 4), C1, 1, Ca, 1, 1, 1⟩, 1 / 8, 5 / 4, 1, 5, 2, 1⟩
theorem Fx_ok {τ : ℝ} (hτ : 0 < τ) {η₀ x C1 Ca : ℝ} {m k : ℕ} (h0 : 0 < x) (h1 : x ≤ 1 / 20) (hη : x < η₀) (hC : 0 < C1) (hCa : 0 < Ca) (hm : ((1 : ℝ) / 2) ^ m ≤ 1 / 20) (hk : 256 ≤ (2 : ℝ) ^ k)
    (hk2 : 8 / (1 / 2) ^ m ≤ (2 : ℝ) ^ k) : (Fx τ hτ η₀ x C1 Ca m k).Ok := by
  have d1 : 0 < 1 - x := by linarith
  set y := x / 20 / (1 - x) with hy
  have yx : y * (1 - x) = x / 20 := by rw [hy]; field_simp
  have y0 : 0 < y := by positivity
  have y1 : y ≤ x / 19 := by nlinarith
  have y2 : x / 20 < y := by nlinarith
  have s0 : 0 < x * y := mul_pos h0 y0
  have s1 : x * y ≤ y / 20 := by nlinarith
  have s2 : x * y ≤ x / 380 := by nlinarith
  have q : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have e : x / 20 / (1 - x) = y := rfl
  refine ⟨?_, by norm_num [Fx], ?_, (fix3_ok).s, by norm_num [Fx]⟩
  · constructor <;> simp only [Fx, Params.ξ₁, Params.δ, e]
    · linarith
    · linarith
    · nlinarith
    · linarith
    · refine ⟨by linarith, ?_, ?_⟩
      · rw [div_lt_iff₀ (by linarith)]; nlinarith
      · rw [lt_div_iff₀ d1]; linarith
    · linarith
    · refine ⟨by linarith, by linarith, ?_⟩
      nlinarith
    · exact ⟨by linarith, by linarith⟩
    · linarith
    · ring
    · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨d1, by linarith, by linarith⟩
    · refine ⟨by norm_num, by norm_num, by linarith, hC, by norm_num, hCa, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨q, hm⟩
    · exact ⟨lt_min (by positivity) (by norm_num), le_rfl⟩
    · exact ⟨⟨k, rfl⟩, by exact_mod_cast hk, by push_cast; exact hk2⟩
    · exact ⟨⟨2 ^ 12, by norm_num [b₀]⟩, 20, by norm_num⟩
  · simp only [FHG.Fix3.κs, FHG.Fix3.ξ, FHG.Fix3.γ, FHG.Fix3.σ, Fx, Params.ξ₁, e]
    rw [div_lt_iff₀ y0]; nlinarith

/-- **`exF` for the class `Fix3.Ok`** -/
theorem exF_ok {τ : ℝ} (hτ : 0 < τ) : ∀ C1 A Cb : ℝ, 0 < C1 → 0 < A → 0 ≤ Cb → ∀ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) → ∀ η > 0, ∀ (Kt : FHG.Fixd → ℝ) (Cad : ℝ → ℝ),
    ∃ F : FHG.Fix3, @FHGR.U.Adm3 item3 F ∧ F.X.P₀.τ = τ ∧ F.X.C₁ = C1 ∧ F.X.η₀ ≤ η ∧ Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K ∧ Cad F.X.P₀.σ ≤ F.X.Cadm ∧
      F.X.d ≤ 1 / 20 ∧ A * F.X.d ≤ 1 / 4 ∧ A * F.X.d * max C1 Cb ≤ C1 / 4 ∧ Cσ F.X.P₀.σ * (1 + F.X.C₂) * F.X.d ^ F.X.P₀.σ ≤ F.X.C₂ / 4 := by
  intro C1 A Cb h1 hA hCb Cσ hCσ η hη Kt Cad
  set η₀ := min η (1 / 10)
  have e0 : 0 < η₀ := lt_min hη (by norm_num)
  set x := η₀ / 2
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 / 20 := by have : η₀ ≤ 1 / 10 := min_le_right _ _; show η₀ / 2 ≤ _; linarith
  set s := x * (x / 20 / (1 - x)) / 8000 with hs
  have s0 : 0 < s := by have : 0 < 1 - x := by linarith
                        positivity
  -- `d`
  have t1 : Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t2 : Tendsto (fun m : ℕ => (((1 : ℝ) / 2) ^ m) ^ s) atTop (𝓝 0) := by
    have := t1.rpow_const (p := s) (Or.inr s0.le); rwa [Real.zero_rpow s0.ne'] at this
  have ev : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 0) → ∀ {c a : ℝ}, 0 < a → ∀ᶠ m in atTop, c * u m ≤ a := by
    intro u hu c a ha
    have := hu.const_mul c; rw [mul_zero] at this; exact this.eventually (ge_mem_nhds ha)
  obtain ⟨m, m1, m2, m3, m4⟩ := ((ev t1 (c := 1) (show (0 : ℝ) < 1 / 20 by norm_num)).and ((ev t1 (c := A) (show (0 : ℝ) < 1 / 4 by norm_num)).and
    ((ev t1 (c := A * max C1 Cb) (show 0 < C1 / 4 by positivity)).and (ev t2 (c := Cσ s * (1 + 1)) (show (0 : ℝ) < 1 / 4 by norm_num))))).exists
  rw [one_mul] at m1
  -- `K`
  set k0 := Kt (FH.T.U.R3G.preK (Fx τ hτ η₀ x C1 (max 1 (Cad s)) m 0).X)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop (max (max 256 (8 / (1 / 2) ^ m)) k0)).exists
  have ok := Fx_ok hτ (C1 := C1) (Ca := max 1 (Cad s)) x0 x1 (show x < η₀ by show η₀ / 2 < η₀; linarith) h1 (by positivity) m1 ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  refine ⟨Fx τ hτ η₀ x C1 (max 1 (Cad s)) m k, by unfold FHGR.U.Adm3; exact ok, rfl, rfl, min_le_left _ _, ?_, le_max_right _ _, m1, m2, ?_, m4⟩
  · show k0 ≤ ((2 ^ k : ℕ) : ℝ)
    push_cast; exact (le_max_right _ _).trans hk
  · refine le_trans (le_of_eq ?_) m3
    show A * (1 / 2) ^ m * max C1 Cb = _; ring
#print axioms Fx_ok
#print axioms exF_ok
end FH.R3
