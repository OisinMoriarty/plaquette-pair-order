/- Removing the tilt after integration. No individual current or
   crossing-count estimate is needed here. -/
import FH.J8_Mass
import FH.J8_Ray
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

variable {α β t p a T x y v ω V δ : ℝ}

lemma exp_hold {X Y : ℝ≥0∞} (hα : 0 < α) (hβ : 0 < β)
    (hx : X ≤ er (Real.exp x)) (hy : Y ≤ er (Real.exp y)) :
    X^α * Y^β ≤ er (Real.exp (α*x + β*y)) := by
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hx hα.le)
    (ENNReal.rpow_le_rpow hy hβ.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  ring_nf

lemma remove (h : KQ.Sup S Φ) {z w : V3_D}
    (hα : 0 < α) (hβ : 0 < β) (hab : α + β = 1) (hw : z = β • w)
    (tilt : lower V (mass S z Q F dat G))
    (near : mass S w Q F dat G ≤ er (Real.exp y))
    (gap : α*x + β*y < V) : lower x (mass S 0 Q F dat G) := by
  rw [KQ.low_iff] at tilt ⊢
  by_contra! bad
  have hZ := hold hα hβ hab h 0 w Q F dat G
  have e : (fun i => α * (0:V3_D) i + β * w i) = z := by
    rw [hw]; funext i; simp
  rw [e] at hZ
  have lt := ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos V) |>.2 (Real.exp_lt_exp.2 gap)
  exact lt.not_ge (tilt.trans (hZ.trans (exp_hold hα hβ bad.le near)))

def tolerance (t ω : ℝ) := t * ω / (4 * (t+2))

lemma slope_gap (ht : 0 < t) (hw : 0 < ω) (hT : 0 < T)
    (ex : y ≤ x + t * (v + ω/2)) (fen : v - x ≤ V) (p : ℝ) :
    t/(1+t) * (p - T * (V + ω)) + 1/(1+t) * (p + T * (y + tolerance t ω)) <
      p + T * (x - tolerance t ω) := by
  have e : tolerance t ω * (t+2) = t*ω/4 := by unfold tolerance; field_simp
  have l : t * (-(V + ω)) + y + tolerance t ω < (1+t) * (x - tolerance t ω) := by
    linarith only [e,ex,mul_le_mul_of_nonneg_left fen ht.le, mul_pos ht hw]
  field_simp
  linarith only [mul_lt_mul_of_pos_left l hT]

lemma combine {q : V3_D → ℝ} {z v : V3_D} (h : KQ.Sup S Φ)
    (ht : 0 < t) (hw : 0 < ω) (hT : 0 < T)
    (ex : q (z + t • z) ≤ q z + t * (dot3_D z v + ω/2))
    (fen : dot3_D z v - q z ≤ qstar q v)
    (tilt : lower (p + T * (q z - tolerance t ω)) (mass S (a • z) Q F dat G))
    (near : mass S (a • (z + t • z)) Q F dat G ≤
      er (Real.exp (p + T * (q (z + t • z) + tolerance t ω)))) :
    lower (p - T * (qstar q v + ω)) (mass S 0 Q F dat G) := by
  have hp : 0 < 1+t := by positivity
  refine remove (α := t/(1+t)) (β := 1/(1+t)) h (by positivity) (by positivity)
    (by field_simp; ring) ?_ tilt near (slope_gap ht hw hT ex fen _)
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp

end FH.J8
#print axioms FH.J8.combine
