/-
FH.Gc7_Powers. Powers from the B.6 amplitude and lower height in Range 2.
-/
import FH.Gc7_Budget
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}

theorem powers (hf : F.Ok) (h : 1 ≤ u) (q : FHG.Par) (μ m : ℝ)
    (M : FHG.Model) (H : ℝ≥0∞) :
    let P := FHG.prm M F q μ m
    u^P.σ * u^(2+3*P.σ) ≤ (u^(-P.δ))^2 * TT P H u ∧
    TT P H u ≤ u^3 ∧ u^(2+3*P.σ) ≤ u^3 := by
  let P := FHG.prm M F q μ m
  change u^P.σ * u^(2+3*P.σ) ≤ (u^(-P.δ))^2 * TT P H u ∧
    TT P H u ≤ u^3 ∧ u^(2+3*P.σ) ≤ u^3
  have s0 : 0 < P.σ := hf.x.g11.1
  have s1 : 50 * P.σ < 1-2*P.γ := hf.x.g11.2.1
  have t0 : 0 < P.θ₁ := lt_trans (by positivity) (show 50 * P.σ < P.θ₁ from hf.x.g11.2.2.2.2.1)
  have g0 : 0 < P.γ := hf.gpos
  have u0 : 0 < u := lt_of_lt_of_le zero_lt_one h
  have am : u^(-P.γ) ≤ amp P H u := le_max_left _ _
  have am' : amp P H u ≤ 1 := max_le (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith))
    ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)))
  have am0 := (Real.rpow_pos_of_pos u0 _).le.trans am
  refine ⟨?_,?_,?_⟩
  · unfold TT
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) am 2) (by positivity : 0 ≤ u^3)) (sq_nonneg (u^(-P.δ))))
    rw [← Real.rpow_add u0, ← Real.rpow_two (u^(-P.δ)), ← Real.rpow_two (u^(-P.γ)), ← Real.rpow_mul u0.le, ← Real.rpow_mul u0.le]
    rw [← Real.rpow_natCast, ← Real.rpow_add u0, ← Real.rpow_add u0]
    apply Real.rpow_le_rpow_of_exponent_le h
    unfold Params.δ; push_cast; linarith
  · unfold TT
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ am0 am')
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h
    push_cast; linarith

theorem cs (F : FHG.Fix3) : 0 < FHG.cstar F.X.P₀ := by
  unfold FHG.cstar
  exact Real.rpow_pos_of_pos (by positivity) _

theorem eventual_log (hf : F.Ok) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ L, FHG.cstar F.X.P₀ * u ^ F.ξ ≤ L →
      C ≤ (u^(-F.X.P₀.δ))^2*L := by
  have ex : 0 < F.ξ + -F.X.P₀.δ * 2 := by
    unfold FHG.Fix3.ξ Params.δ
    linarith [hf.x.g11.2.2.2.2.2.1,hf.x.g11.1]
  filter_upwards [(tendsto_rpow_atTop ex).eventually_ge_atTop (C/FHG.cstar F.X.P₀),
    eventually_gt_atTop 0] with u a b
  intro L hl
  have x := mul_le_mul_of_nonneg_left hl (sq_nonneg (u^(-F.X.P₀.δ)))
  refine le_trans ?_ x
  rw [Real.rpow_add b,Real.rpow_mul b.le,Real.rpow_two] at a
  linarith only [(div_le_iff₀ (cs F)).mp a]

#print axioms powers
#print axioms eventual_log
end FH.Gc7
