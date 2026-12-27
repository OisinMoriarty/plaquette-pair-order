/-
FH.Gc7_Bands. Uniform margin in the side parameter across all admissible walls.
-/
import FH.Gc7_Powers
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

/-- Pay simultaneously for the wall current bound and the full potential change. -/
theorem margin (hf : F.Ok) (C K : ℝ) (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ u : ℝ in atTop, ∀ L, FHG.cstar F.X.P₀ * u ^ F.ξ ≤ L →
    ∀ (M : FHG.Model) (q : FHG.Par) (μ m N : ℝ) (H : ℝ≥0∞),
    let P := FHG.prm M F q μ m
    0 ≤ N → N ≤ K * u^(2+3*P.σ) →
    Room (u^(-P.δ)) (TT P H u) L (C*(u^2+1)) (F.X.C₂ * u^(2+P.σ)) (F.X.Cadm * TT P H u) N
      (|F.X.Cadm| * u^3) := by
  filter_upwards [eventual_log hf (512*(|F.X.C₂| + |F.X.Cadm| + 2)),
    (tendsto_rpow_atTop hf.x.g11.1).eventually_ge_atTop (512*(K+1) + 32*(C*2+1)),
    eventually_ge_atTop 1] with u lg l h
  intro L z M q μ m N H
  let P := FHG.prm M F q μ m
  intro _ n0 n
  have u0 : 0 < u := by linarith
  have s0 : 0 < P.σ := hf.x.g11.1
  have l0 := (mul_pos (cs F) (Real.rpow_pos_of_pos u0 _)).le.trans z
  let B := u^(2+3*P.σ)
  have b1 : 1 ≤ B := Real.one_le_rpow h (by positivity)
  have b2 : u^2 ≤ B := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  have b0 := (zero_le_one.trans b1)
  have x1 : u^(-P.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by unfold Params.δ; linarith)
  have x0 := (Real.rpow_pos_of_pos u0 (-P.δ)).le
  have t0 : 0 ≤ TT P H u := by unfold TT; positivity
  obtain ⟨p,t,_⟩ := powers hf h q μ m M H
  have d : B ≤ TT P H u :=
    calc B ≤ u^P.σ * B := le_mul_of_one_le_left b0 (Real.one_le_rpow h s0.le)
         _ ≤ (u^(-P.δ))^2 * TT P H u := p
         _ ≤ _ := mul_le_of_le_one_left t0 (pow_le_one₀ x0 x1)
  refine free_room x0 x1 t0 l0 n0 (lg L z) ?_ ?_ ?_ ?_ ?_
  · refine le_trans ?_ p
    have k : 512*(K+1) ≤ u^P.σ := by
      change _ ≤ u^P.σ at l
      linarith
    linarith only [n,b1,mul_le_mul_of_nonneg_right k b0]
  · refine le_trans ?_ p
    have k : 32*(C*2+1) ≤ u^P.σ := by
      change _ ≤ u^P.σ at l
      linarith
    linarith only [b1,mul_le_mul_of_nonneg_right k b0,
      mul_le_mul_of_nonneg_left (add_le_add b2 b1) hC.le]
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le h
        (show 2+P.σ ≤ 2+3*P.σ by linarith)).trans d) (abs_nonneg _))
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) t0
  · exact mul_le_mul (le_abs_self _) t t0 (abs_nonneg _)

#print axioms margin
end FH.Gc7
