/- Explicit small-tail cutoff for the F.17b estimate, chosen before the candidate and history. -/
import FH.V22_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

theorem widths (j : ℕ) : 0 < width j ∧ width j ≤ 1 := by
  unfold width
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩

theorem cutoff (hy : FixOk Y) (he : 0 < ε) :
    ∃ j, width j ^ (1-Y.P₀.σ) * (allowance Y + 1) ≤ ε := by
  have s : 0 < 1-Y.P₀.σ := by linarith [hy.g11,θ_pos hy,hy.g12.2.2]
  have z := (tendsto_rpow_neg_atTop s).comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2))
  have p : 0 < allowance Y + 1 := by unfold allowance;linarith [hy.pos.2.2.2.2.2.1]
  obtain ⟨j,h⟩ := (z.eventually_le_const (div_pos he p)).exists
  refine ⟨j,?_⟩
  rw [width,Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),←le_div_iff₀ p]
  exact h

theorem tail_factor (hy : FixOk Y) (hp : 1 ≤ c.D)
    (hs : SameP Y.P₀ c.P) (a : w.A c q₀ ≤ allowance Y * c.T)
    (d : width j ^ (1-Y.P₀.σ) * (allowance Y+1) ≤ ε) :
    width j ^ (1-c.P.σ) * Ahat Y c w q₀ / c.T ≤ ε := by
  have p := zero_lt_one.trans_le hp
  have l : 0 < c.T := by have := amp_pos c.P c.H p;unfold Case.T TT; positivity
  have e : c.D ^ (-Y.κd/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp
    (by linarith [hy.g8.1])
  rw [hs.2.2.1,mul_div_assoc]
  refine le_trans ?_ d
  have m := (widths j).1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Ahat,div_le_iff₀ l]
  linarith only [a,mul_le_mul_of_nonneg_right e l.le]

#print axioms cutoff
#print axioms tail_factor
end FH.V22
