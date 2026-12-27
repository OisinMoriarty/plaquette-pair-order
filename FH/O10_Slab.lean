/-
FH.O10_Slab. The precise slab premise of Rules10 and enlargement of its common constant.
-/
import FH.O10_Transfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.O10
open FH FHG Classical
local notation "er" => ENNReal.ofReal
open Matrix
variable {n u v L : ℕ} {B C r s : ℝ} {Z : ℕ → ℝ≥0∞}
variable {A D T U : Sq n} {M : ℕ → Sq n}

theorem Transfer.slab (t : Transfer M Z L B) (hL : 1 ≤ L) (hb : 0 ≤ B) :
    FHGR.Slab Z L (2*B) (free M) := by
  have h : B*L^2 ≤ 2*B*(L:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine ⟨?_,?_,?_,t.finite⟩
  · intro u v p q
    rw [←Real.exp_le_exp,t.efree (by omega),Real.exp_add,Real.exp_add,
      t.efree p,t.efree q,mul_comm _ (Real.exp _)]
    exact ((t.cut _ _ p q).more (t.nn _ (by omega)) h).back.trans
      (mul_le_mul_of_nonneg_left (mass_mul (t.nn u p) (t.nn v q)) (Real.exp_pos _).le)
  · intro u p
    refine ⟨n,M u,t.dim,(t.efree p).symm,?_,t.close p⟩
    intro k
    have pos : 1 ≤ 2*(k+1)*u := by nlinarith
    rw [tot_eq,t.efree pos]
    exact (t.doubling p hb k).total
  apply (t.opn L hL).trans
  rw [Real.exp_add,t.efree hL,mul_comm (mass (M L))]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (t.nn _ hL).mass_nn)

theorem slab_mono {F : ℕ → ℝ} (z : FHGR.Slab Z L B F) (bc : B ≤ C) :
    FHGR.Slab Z L C F := by
  have h := mul_le_mul_of_nonneg_right bc (sq_nonneg (L:ℝ))
  refine ⟨fun u v p q => (z.sub u v p q).trans (by linarith),?_,
    z.opn.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))),z.fin⟩
  intro u p
  obtain ⟨n,A,c,d,a,b⟩ := z.mat _ p
  refine ⟨n,A,c,d,?_,?_⟩
  · intro k
    by_cases g : 0 ≤ FHG.Fin.tot A (k+1)
    · exact le_trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right bc (by positivity : (0:ℝ) ≤ k+1)) (sq_nonneg _)))) g) (a k)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (le_of_not_ge g)) (Real.exp_pos _).le
  refine le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h)) ?_)) b
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _

#print axioms Transfer.slab
#print axioms slab_mono
end FH.O10
