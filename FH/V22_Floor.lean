/- Sharp lower test for the selected wall subsequence. -/
import FH.V22_Paid
import FH.V22_At
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd}  {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ}
   {L : FluxSys} {s : ℕ → ℕ} {y N : ℝ}

theorem Trace.floors (h : Trace cs ws L N) (p : 0 < N) (hy : FixOk Y)
    (hc : FH.U.Need_CapsNear rk Y) (hk : (b₀:ℝ)/2 ≤ kmax)
    (h6 : Slopes rk Y D) (hd : D ≤ Df0)
    (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) (v : Regular cs) :
    Floors rk Y cs ws (Cost q ℓ L).toReal := by
  have fin := h.cost p r.density ℓ
  obtain ⟨C,_,t⟩ := h6 (r.at_threshold hd)
  intro ε e
  let B := (Cost q ℓ L).toReal
  have y : Cost q ℓ L < er (B + ε/4) := by
    have m := ENNReal.toReal_nonneg (a:=Cost q ℓ L)
    have a : B < B+ε/4 := by linarith
    have b : 0 < B+ε/4 := by unfold B;linarith
    exact (ENNReal.ofReal_toReal fin).symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff b).mpr a)
  have u : 0 < ε/4 := by positivity
  filter_upwards [h.lower r v hy hk hc y,t,r.remainder v hy u,FH.U.ev_rates hy r.normal.sq.old C u]
    with n d b m k
  have a : 0 ≤ (cs n).D := by linarith [v.large n]
  have u : 0 ≤ (cs n).T := by unfold Case.T TT;positivity
  exact initial_floor u (initial (r.fails n) (r.normal.ok n) d b) k.2.1 k.2.2.1 m

#print axioms Trace.floors
end FH.V22
