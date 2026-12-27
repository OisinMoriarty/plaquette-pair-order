/-
FH.Ts17_Bad. The signed deviations which can cause a bad tile cost at least half the tolerance times its area. This applies to all segments at once.
-/
import FH.Ts17_Temporal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}

theorem Data.bad_spatial (s : Data P R lam rec D) (mem : T ∈ tilesAt j)
    (ht : T.f.temporal = false)
    (lev : j+m ≤ lastLevel P.B R.s) (cut : 48*D/2^m ≤ P.h₀/4)
    (bad : Bad P P.h₀ R lam T) :
    P.h₀/2*T.width R^2 ≤ due P R lam rec m T := by
  have low : tol P + 48*D/2^m ≤ P.h₀/2 := by
    unfold tol
    linarith only [min_le_right (1:ℝ) (P.h₀/4),cut]
  have event : ∃ b θ, P.h₀*T.width R^2 < |seg R lam T b θ| := by
    simp only [Bad,ht,Bool.false_eq_true,if_false] at bad
    obtain ⟨t,g|g⟩ := bad
    · exact ⟨true,t,by simpa [seg,check] using g⟩
    exact ⟨false,t,by simpa [seg,check] using g⟩
  obtain ⟨b,θ,k⟩ := event
  refine le_trans ?_ (le_add_of_nonneg_left
    (show 0 ≤ fee P R lam T + 2*KP R rec T from add_nonneg (fee_nn s.p ..) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg (T.width R)),
    k,s.prefix mem lev ht b θ]

theorem Data.bad (s : Data P R lam rec D) (mem : T ∈ tilesAt j)
    (lev : j+m ≤ lastLevel P.B R.s) (cut : 48*D/2^m ≤ P.h₀/4)
    (bad : Bad P P.h₀ R lam T) (f : ¬ frozen R lam T) :
    P.h₀/2*T.width R^2 ≤ due P R lam rec m T := by
  cases e : T.f.temporal
  · exact s.bad_spatial mem e lev cut bad
  exact s.bad_time e bad f m

#print axioms Data.bad
end FH.Ts17
