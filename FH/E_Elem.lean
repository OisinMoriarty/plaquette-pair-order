/-
FH.E_Elem: elementary steps of Part E, proved: numerical constants and exponents of E.5-E.9, the choice of `K` in E.10, the per-cell bound of
E.12(4), the laminate identity of E.21, the bound for the exposed slopes that E.21 does not state, the scaling exponent of E.10.
-/
import FH.E_Conv
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Exponents and constants of E.6-E.9 -/
theorem betaG_pos {ω : ℝ} (h : 1 ≤ ω) : 0 < betaG ω ∧ betaG ω ≤ 7e-16 := by
  have h0 : 0 < ω ^ (-(9 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : ω ^ (-(9 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  unfold betaG; constructor <;> nlinarith
/-- `3 - 4/q_int = 2 + β_G/(2+β_G) ≥ 2 + η₀` (end of the proof of E.9) -/
theorem gain_exponent {ω : ℝ} (h : 1 ≤ ω) : 3 - 4 / qint ω = 2 + betaG ω / (2 + betaG ω) ∧ 2 + eta0 ω ≤ 3 - 4 / qint ω := by
  obtain ⟨h1, h2⟩ := betaG_pos h
  have e : 3 - 4 / qint ω = 2 + betaG ω / (2 + betaG ω) := by unfold qint; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h3 : eta0 ω = 3 / 7 * betaG ω := by unfold eta0 betaG; ring
  rw [h3, add_le_add_iff_left, le_div_iff₀ (by linarith)]
  nlinarith
/-- E.6, last line; E.5, last line; E.7: `A₀ = 512²/8·C₄`, `8·500A₀β_G ≤ 1/2`; `64·2·1.01·4096 ≤ 5.3·10⁵` -/
theorem constants {ω : ℝ} (h : 1 ≤ ω) : (8 * 1944 * 345 : ℝ) < 5.4e6 ∧ (53 * 6.5 : ℝ) < 345 ∧ (24 + 1536 + 384 : ℝ) = 1944 ∧
    (512 ^ 2 / 8 * 5.4e6 : ℝ) ≤ 1.77e11 ∧ 8 * (500 * (1.77e11 * ω ^ (9 / 2 : ℝ)) * betaG ω) ≤ 1 / 2 ∧ (64 * (2 * 1.01) * 4096 : ℝ) ≤ 5.3e5 := by
  have h0 : ω ^ (9 / 2 : ℝ) * ω ^ (-(9 / 2 : ℝ)) = 1 := by rw [← Real.rpow_add (by linarith)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have : 8 * (500 * (1.77e11 * ω ^ (9 / 2 : ℝ)) * betaG ω) = 8 * 500 * 1.77e11 * 7e-16 * (ω ^ (9 / 2 : ℝ) * ω ^ (-(9 / 2 : ℝ))) := by unfold betaG; ring
  rw [this, h0]; norm_num
/-- E.9: "any smaller positive `η₀` is also admissible, with the same constant" -/
theorem Gain.mono {C e e' ω : ℝ} (h : Gain C e ω) (hC : 0 < C) (he : e' ≤ e) : Gain C e' ω := by
  intro q cq Cq hq hr x₀ ρ hρ u p J h1 h2 h3 h4 s hs hsρ
  refine (h q cq Cq hq hr x₀ ρ hρ u p J h1 h2 h3 h4 s hs hsρ).trans ?_
  have h5 : (s / ρ) ^ (2 + e) ≤ (s / ρ) ^ (2 + e') :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hs hρ) ((div_le_one hρ).2 hsρ) (by linarith)
  have h6 : 0 ≤ en (Qs ρ x₀) J := integral_nonneg fun _ => sq_nn _
  gcongr
theorem E_9_of_one (h : ∀ ω : ℝ, 1 ≤ ω → ∃ C > 0, Gain C (eta0 ω) ω) : E_9 := by
  intro ω hω
  obtain ⟨C, hC, hg⟩ := h ω hω
  exact ⟨C, hC, fun e _ he => hg.mono hC he⟩

/-! ## E.10 -/
/-- power count of (E13): `θ^{-1}·θ^{2γ-2}·θ^{2+e} = θ^{2γ-1+e}` -/
theorem E10_power {θ γ e : ℝ} (hθ : 0 < θ) : θ⁻¹ * θ ^ (2 * γ - 2) * θ ^ (2 + e) = θ ^ (2 * γ - 1 + e) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hθ, ← Real.rpow_add hθ]; congr 1; ring
/-- Choice of `K`. The text (1573) says `θ = r/D`, `K ≤ D/r ≤ 2K²`. Theorem F.22 uses trial sides `ϱ₀ ∈ [(2K²)^{-1}, 2K^{-1}]`, so `θ` up to `2/K`;
the statement below has this range. `K₀` depends on the constants and on a bound `Eb` for `E₀`, not on `α`-levels, `λ` or `θ`. -/
theorem E10_choice {Cg α γ e c₁ c₂ ρ₀ Eb : ℝ} (hCg : 0 < Cg) (hα : α < 1) (hγ : (1 - e) / 2 < γ) (h1 : 0 < c₁) (h2 : 0 < c₂) (hρ : 0 < ρ₀) :
    ∀ ε > 0, ∃ K₀ > 0, ∀ K ≥ K₀, ∀ θ, 0 < θ → θ ≤ 2 / K → ∀ E₀, 0 ≤ E₀ → E₀ ≤ Eb → rhsE13 Cg α γ e c₁ c₂ ρ₀ E₀ θ ≤ ε := by
  intro ε hε
  have hx : 0 < 2 * γ - 1 + e := by linarith
  set B := 6 * c₂ * c₁ ^ (2 + e) * Cg * Eb / ((1 - 2 ^ (α - 1)) * ρ₀ ^ (2 + e)) with hB
  have hden : 0 < (1 - (2 : ℝ) ^ (α - 1)) * ρ₀ ^ (2 + e) := by
    have : (2 : ℝ) ^ (α - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hρ _)
  have ht : Tendsto (fun θ : ℝ => B * θ ^ (2 * γ - 1 + e)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (2 * γ - 1 + e) (Or.inr hx.le)).tendsto.const_mul B
    rwa [Real.zero_rpow hx.ne', mul_zero] at this
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨3 / d, by positivity, fun K hK θ hθ hθK E₀ hE hEb => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h3 : θ < d := by
    refine hθK.trans_lt ?_
    rw [ge_iff_le, div_le_iff₀ hd] at hK
    rw [div_lt_iff₀ hK0]; linarith
  have h4 := hball (y := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ]; exact h3)
  refine le_trans ?_ h4.le
  unfold rhsE13
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hθ.le _)
  rw [hB]
  have : 0 < c₁ ^ (2 + e) := Real.rpow_pos_of_pos h1 _
  gcongr

/-! ## E.12(4) and E.21, algebra -/
/-- mean square of an affine function with end values `a, b` against the larger end value -/
theorem affine_cell (a b : ℝ) : max |a| |b| ^ 2 ≤ 4 * ((a ^ 2 + a * b + b ^ 2) / 3) := by
  rcases max_cases |a| |b| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sq_abs]
  · nlinarith [sq_nonneg (a + 2 * b)]
  · nlinarith [sq_nonneg (2 * a + b)]
def cross (v w : V) : V := ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
/-- E.21: `n × ((w₁-w₂) × n) = w₁ - w₂` for a unit vector `n ⟂ w₁-w₂` -/
theorem laminate (n d : V) (hn : sq n = 1) (ho : dot n d = 0) : cross n (cross d n) = d := by
  have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [sq, Fin.sum_univ_three] using hn
  have h2 : n 0 * d 0 + n 1 * d 1 + n 2 * d 2 = 0 := by simpa [dot, Fin.sum_univ_three] using ho
  funext i
  fin_cases i
  · simp only [cross, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
    linear_combination d 0 * h1 - n 0 * h2
  · simp only [cross, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
    linear_combination d 1 * h1 - n 1 * h2
  · simp only [cross, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons]
    linear_combination d 2 * h1 - n 2 * h2
/-- the two phases: `w + (1-λ)(w₁-w₂) = w₁`, `w - λ(w₁-w₂) = w₂` -/
theorem phases (w₁ w₂ : V) (l : ℝ) : (l • w₁ + (1 - l) • w₂) + (1 - l) • (w₁ - w₂) = w₁ ∧ (l • w₁ + (1 - l) • w₂) - l • (w₁ - w₂) = w₂ := by
  constructor <;> funext i <;> simp <;> ring
/-- What E.21 as written gives for the slopes used in D.17 (`|v_k| ≤ M_v`): only for nonempty `G_k`, and with `ϱ'` added. -/
theorem slope_bound {U₁ : V → V} {v : V} {G : Set V} {B ϱ : ℝ} (hne : G.Nonempty) (h1 : ∀ x, nE (U₁ x) ≤ B) (h2 : ∀ x ∈ G, nE (U₁ x - v) ≤ ϱ) :
    nE v ≤ B + ϱ := by
  obtain ⟨x, hx⟩ := hne
  have h3 : v = U₁ x + (-1 : ℝ) • (U₁ x - v) := by funext i; simp
  rw [h3]
  refine (nE_add _ _).trans ?_
  rw [nE_smul]; norm_num
  exact add_le_add (h1 x) (h2 x hx)

#print axioms gain_exponent
#print axioms constants
#print axioms E_9_of_one
#print axioms E10_choice
#print axioms laminate
#print axioms slope_bound
end FHE
