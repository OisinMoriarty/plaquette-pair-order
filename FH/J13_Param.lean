/- Constants for the small-width and graded alternatives. -/
import FH.J13_Mesh
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J13
open FH FH.DR FH.R8 FH.R8.Q FH.F8
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params}
  {P₀ : Params} {c : DConst} {A : PriorPreds}
  {w a C B e D T : ℝ}
  {lam : Record} {b : V3_D} {n k : ℕ}


def unitCost (P₀ : Params) (c : DConst) :=
  |FH.KQ.Kb P₀.τ c.cμ| + |c.Mp|

def price (P₀ : Params) (c : DConst) (e B T : ℝ) :=
  max (1024 * unitCost P₀ c) (e + B + 8*T + 1)

lemma pay₁ (t : StateOk P₀ c S) {x : ℝ} (hx : 1 ≤ 1024*x) (a e B T : ℝ) :
    FH.KQ.Kb S.P.τ c.cμ ≤ S.P.p + price P₀ c e B T * (a^2+x) := by
  rw [t.same.τ]
  have h := t.pr
  have hh : FH.KQ.Kb P₀.τ c.cμ ≤ S.P.p + unitCost P₀ c := by
    unfold unitCost
    linarith [le_abs_self (FH.KQ.Kb P₀.τ c.cμ),neg_le_abs S.P.p,le_abs_self c.Mp]
  have p : 0 ≤ unitCost P₀ c := by unfold unitCost;positivity
  refine hh.trans (add_le_add le_rfl (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (show 0 ≤ a^2+x by linarith [sq_nonneg a]))))
  linarith only [mul_le_mul_of_nonneg_left hx p,mul_nonneg p (sq_nonneg a)]

lemma pay₂ {p r t u v : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (hp : r ≤ p + e * a^2) (hu : u ≤ 8*(v^2 + t)) :
    max p r + B*v^2 + T*u ≤ p + price P₀ c e B T * (a^2+(v^2 + t)) := by
  have nn : 0 ≤ a^2+(v^2 + t) := by positivity
  have ma : max p r ≤ p + e * a^2 :=
    max_le (le_add_of_nonneg_right (by positivity)) hp
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) nn))
  linarith only [nn,ma,mul_le_mul_of_nonneg_left hu hT,
    mul_nonneg he (add_nonneg (sq_nonneg v) ht),
    mul_nonneg hB (add_nonneg (sq_nonneg a) ht),mul_nonneg hT (sq_nonneg a)]

end FH.J13
#print axioms FH.J13.pay₂
