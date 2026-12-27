/-
Move, skew and current bounds for the real tilted kernel. No cancellation of slope terms is used.
-/
import FH.RT_Setup
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskT
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu FH.RiskC
open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W FHGR.U.X
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par} {P : Params}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j d : ℕ} {t : Thr} {Q : Box} {lam : Record}
variable {y : Fld} {ext : ExtM} {Φ : MPot}

variable {n : ℕ}

theorem disp2 (a a' : Letter) : |((a.n - a'.n : ℤ) : ℝ)| ≤ 2 := by
  cases a <;> cases a' <;> norm_num [Letter.n]

theorem vec_bd (y : Fld) : n3 y.vec ≤ y.nm := by
  simp [n3,FHG.Fld.vec,FHG.Fld.nm,Fin.sum_univ_three]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y.s])

theorem field_nn (y : Fld) : 0 ≤ y.nm := Real.sqrt_nonneg _

theorem skew_bd (hor : Bool) (e : FreeEvent) : |FHG.skw hor e| ≤ 4 := by
  cases e with
  | pin => norm_num [FHG.skw]
  | move x h a b a' b' =>
    simp only [FHG.skw]
    split
    · have d := disp2 a a'
      push_cast at d
      rw [abs_mul,abs_mul]; split <;> norm_num <;> linarith
    norm_num

theorem skew_err (y : Fld) (e : FreeEvent) : |y.s * FHG.skw y.hor e| ≤ y.nm * 4 := by
  have c : |y.s| ≤ y.nm := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg y.b1,sq_nonneg y.b2,sq_nonneg y.v]
  rw [abs_mul]; exact mul_le_mul c (skew_bd ..) (abs_nonneg _) (field_nn _)

theorem mv_err (y : Fld) (e : FreeEvent) : |BR.mvE y.vec e| ≤ y.nm * 2 := by
  cases e with
  | pin => simp [BR.mvE,field_nn]
  | move x h a b a' b' =>
    simp only [BR.mvE,abs_mul]
    apply mul_le_mul _ (disp2 a a') (abs_nonneg _) (field_nn _)
    split <;> exact (BR.abs_le_n3 _ _).trans (vec_bd y)

theorem current_err (ν : |P.ν| ≤ 6) (y : Fld) (Q : Box)
    (ev : Fin n → FreeEvent) (w : Word) (l : List Timed) :
    |∑ i, y.vec i * current P Q ev (occupation Q w l) i| ≤ y.nm * (2*n + 8*Q.vol) := by
  have a2 : ∑ i, y.vec i * current P Q ev (occupation Q w l) i =
      ∑ i, BR.mvE y.vec (ev i) + y.vec 2 * (occupation Q w l - P.ν * Q.vol) := by
    simp only [Fin.sum_univ_three, current, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ev i with
    | pin => simp [BR.mvE]
    | move x h => cases h <;> simp [BR.mvE]
  rw [a2,mul_add]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun i _ => mv_err y (ev i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [abs_mul]
  refine mul_le_mul ((BR.abs_le_n3 _ _).trans (vec_bd y)) ?_ (abs_nonneg _) (field_nn _)
  refine (abs_sub ..).trans ?_
  have hv : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  rw [abs_mul,abs_of_nonneg hv]
  linarith [BR.occ_bounds Q w l,mul_le_mul_of_nonneg_right ν hv]
#print axioms current_err
#print axioms skew_err
end FH.RiskT
