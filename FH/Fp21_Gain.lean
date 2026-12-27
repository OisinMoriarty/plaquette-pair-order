/-
FH.Fp21_Gain. Quantitative contraction from the central volume, with a reserve for the seams.
-/
import FH.Fp21_Budget
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

def speed : ℝ := 1 - 1/65536
def spare (η : ℝ) : ℝ := η/524288
theorem speed_pos : 0 < speed := by norm_num [speed]
theorem spare_pos (h : 0 < η) : 0 < spare η := by unfold spare;positivity
theorem speed_lt : speed < 1 := by norm_num [speed]

theorem contract (p : Seat Q R D) {x m y : ℝ}
    (hv : 0 ≤ v) (he : 0 ≤ η) (hm : 0 ≤ m)
    (cost : 8*L ≤ v*spare η*D) :
    (x + v*(y+η/2))*R.vol + (x + v*(y+η+m+spare η))*(Q.vol - R.vol) +
      L * D^2 ≤ (x + v*(y+η+m*speed))*Q.vol := by
  have h₁ : L * D^2 ≤ v*spare η*Q.vol := by
    have a := mul_le_mul_of_nonneg_right cost (sq_nonneg D)
    have b := mul_le_mul_of_nonneg_left p.floor (show 0 ≤ v*spare η by unfold spare;positivity)
    linarith only [a,b]
  have h₂ := mul_le_mul_of_nonneg_left p.share (show 0 ≤ v*m by positivity)
  have h₃ := mul_le_mul_of_nonneg_left p.share (show 0 ≤ v*η by positivity)
  have h₄ : 0 ≤ v*η*R.vol := mul_nonneg (by positivity) (volume_nn R)
  unfold spare speed at *
  linarith only [h₁,h₂,h₃,h₄]

theorem improve (k : Tools rk) (r : Reserve rk X Cs ps c b (shield X.X.P₀))
    (setup : Setup rk X Cs ps c Cb C₀ K w) (arr : Arrives rk X.X.d c)
    (wide : 2048 ≤ X.X.d*c.D) (hw : face X Cs ≤ c.D) (hd : 65536 ≤ c.D)
    {y m : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) (he : 0 ≤ η) (hm : 0 ≤ m)
    (cost : 8*debit X.X.P₀ ≤ v*spare η*c.D)
    (border : Edges rk c b (c.P.p+v*(y+η+m+spare η)))
    (center : ∀ R : Box, R.IsCube → R.s = c.D/16 →
      Inner c b R ((c.P.p+v*(y+η/2))*R.vol)) :
    Cubes rk c b c.D (c.P.p+v*(y+η+m*speed)) := by
  have hz := speed_pos
  have hs : 0 ≤ spare η := by unfold spare;positivity
  refine budget k r setup arr wide hw hd (le_add_of_nonneg_right ?_)
    (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_) border center
    (fun _ _ p => contract p hv he hm cost) <;> positivity

#print axioms improve
end FH.Fp21
