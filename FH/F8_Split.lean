/-
A product cut with the actual seam areas. Time faces need no separation
from integers. A short last strip was already joined on each axis.
-/
import FH.F8_Score
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

structure Data (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) : Prop where
  zero : 0 ≤ g
  one : g ≤ 1
  tilt : FHG.n3 b ≤ 1
  pot : FHGR.U.PotOkM P.ε₀ Φ

variable {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : FHG.MPot} {u : ℕ} {Q : Box}
    {e : FHG.ExtM} {lam : Record} {A B : ℝ}

def Cond (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (u : ℕ) (A B : ℝ) :=
  ∀ V : Box, Block V u → SS P g b Φ V ≤ er (Real.exp (A * V.vol + B * score V u))

set_option maxHeartbeats 1200000 in
theorem cut_mesh (h : Data P g b Φ) (hu : (1:ℝ) ≤ u) (hq : Large Q u) (hB : 0 ≤ B)
    (bound : Cond P g b Φ u A B) (hw : FHG.Unrestr Q lam) (he : FHGR.U.ExtOk e Q lam) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp
      (seam P.τ * (Q.vol / u) + (A * Q.vol + B * score Q (2 * u)))) := by
  classical
  have p : (0:ℝ) < u := by linarith
  obtain ⟨I,x,a,h1,e1⟩ := axisZ Q.x1 p hq.1
  obtain ⟨J,y,b',h2,e2⟩ := axisZ Q.x2 p hq.2.1
  obtain ⟨K,t,c,S,h3,e3⟩ := axisR Q.t0 hu hq.2.2
  let T := I ×ˢ (J ×ˢ K)
  let V := fun i : ℕ × ℕ × ℕ =>
    (⟨x i.1,y i.2.1,a i.1,b' i.2.1,t i.2.2,if i.2.2 ∈ K then c i.2.2 else 1,
      u,⟨(x i.1,y i.2.1),false,false,false⟩,by
        split_ifs with hk
        · exact one_pos.trans_le (h3.one _ hk)
        · exact one_pos⟩ : Box)
  have hV : IsP V I J K x a y b' t c :=
    fun i hi => ⟨rfl,rfl,rfl,rfl,rfl,if_pos (Finset.mem_product.mp (Finset.mem_product.mp hi).2).2⟩
  have v : ∀ i ∈ T, Block (V i) u := by
    intro i hi
    obtain ⟨i1,ir⟩ := Finset.mem_product.mp hi
    obtain ⟨i2,i3⟩ := Finset.mem_product.mp ir
    obtain ⟨_,a1,_,a2,_,a3⟩ := hV i hi
    have s1 := e1.sz i.1 i1
    have s2 := e2.sz i.2.1 i2
    have s3 := e3.sz i.2.2 i3
    refine ⟨?_,?_,rfl,rfl⟩
    · unfold Large; rw [a1,a2,a3];exact ⟨s1.1,s2.1,s3.1⟩
    · rw [a1,a2,a3];exact ⟨s1.2,s2.2,s3.2⟩
  have ne : T.Nonempty := e1.ne.product (e2.ne.product e3.ne)
  have τ := P.hτ
  have prod : ∏ i ∈ T, SS P g b Φ (V i) ≤
      er (Real.exp (∑ i ∈ T, (A * (V i).vol + B * score (V i) u))) := by
    rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    exact Finset.prod_le_prod' fun i hi => bound _ (v i hi)
  refine (cut_prod8 h1 h2 h3 hV ne h.zero h.one h.tilt h.pot hw he).trans
    ((mul_le_mul_left' prod _).trans ?_)
  rw [er_exp]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,vol_eq h1 h2 h3 hV]
  refine add_le_add ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (score_sum h1 h2 h3 hV e1 e2 e3) hB))
  unfold seam
  rw [mul_comm (3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_le Q p e1.cnt e2.cnt e3.cnt) (by positivity)

end FH.F8
#print axioms FH.F8.cut_mesh
