import FH.G22_Zone
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def root (j : ℕ) := (Real.sqrt (2^j))⁻¹

theorem root_pos (j : ℕ) : 0 < root j := by unfold root;positivity

theorem root_top : Tendsto root atTop (𝓝 0) := by
  have x := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_inv,root] using x

theorem root_gap (j : ℕ) : root j ≤ 4*(root j - root (j+1)) := by
  have e : Real.sqrt 2 ≥ 4/3 := Real.le_sqrt_of_sq_le (by norm_num)
  have p : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have r := mul_le_mul_of_nonneg_right p (root_pos j).le
  rw [root] at r
  rw [root,root,pow_succ,Real.sqrt_mul (by positivity),mul_inv_rev]
  linarith

#print axioms root_gap
#print axioms root_top
end FH.G22
