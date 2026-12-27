/-
FH.O10_Transfer. Cut, glue and reverse at a single interface imply all repeated matrix bounds in G.10.
-/
import FH.O10_Matrix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.O10
open FH FHG Classical
local notation "er" => ENNReal.ofReal
open Matrix
variable {n u v L : ℕ} {B C r s : ℝ} {Z : ℕ → ℝ≥0∞}
variable {A D T U : Sq n} {M : ℕ → Sq n}

structure Transfer (M : ℕ → Sq n) (Z : ℕ → ℝ≥0∞) (L : ℕ) (B : ℝ) : Prop where
  dim : (n:ℝ) ≤ Real.exp (2*(L:ℝ)^2)
  nn : ∀ u, 1 ≤ u → NN (M u)
  pos : ∀ u, 1 ≤ u → 0 < mass (M u)
  cut : ∀ u v, 1 ≤ u → 1 ≤ v → Below (M (u+v)) (M u * M v) (B*L^2)
  glue : ∀ u v, 1 ≤ u → 1 ≤ v → Below (M u * M v) (M (u+v)) (B*L^2)
  flip : ∀ u, 1 ≤ u → (M u)ᵀ = M u
  shut : ∀ u, 1 ≤ u → er (Real.exp (-(B*L^2)) * (M u).trace) ≤ Z u
  opn : ∀ u, 1 ≤ u → Z u ≤ er (Real.exp (B*L^2) * mass (M u))
  finite : ∀ u, 1 ≤ u → Z u ≠ ⊤

def free (M : ℕ → Sq n) (u : ℕ) := Real.log (mass (M u))

namespace Transfer
variable (t : Transfer M Z L B)
include t

theorem efree (p : 1 ≤ u) : Real.exp (free M u) = mass (M u) := Real.exp_log (t.pos _ p)

theorem power (p : 1 ≤ u) (k : ℕ) :
    Below (M u ^ (k+1)) (M ((k+1)*u)) (k*(B*L^2)) := by
  induction k with
  | zero => simpa using Below.self (M u)
  | succ k ih =>
    rw [pow_succ,Nat.add_mul _ 1,one_mul]
    convert (ih.mul (.self (M u)) (t.nn u p) (t.nn _ (by nlinarith))).trans
      (t.glue _ u (by nlinarith) p) using 1
    push_cast;ring

theorem doubling (p : 1 ≤ u) (hb : 0 ≤ B) (k : ℕ) :
    Below (((M u)ᵀ * M u) ^ (k + 1)) (M (2*(k+1)*u)) (2*B*(k+1)*L^2) := by
  rw [t.flip u p,←sq,←pow_mul]
  have h := t.power p (2*k+1)
  rw [show 2*k+1+1 = 2*(k+1) by omega] at h
  refine h.more ((t.nn _ p).pow _) ?_
  push_cast
  nlinarith [mul_nonneg hb (sq_nonneg (L:ℝ))]

theorem close (p : 1 ≤ u) :
    er (Real.exp (-(2*B*L^2)) * ((M u)ᵀ * M u).trace) ≤ Z (2*u) := by
  rw [t.flip u p,two_mul u]
  apply le_trans _ (t.shut _ (by omega))
  apply ENNReal.ofReal_le_ofReal
  rw [show -(2*B*(L:ℝ)^2) = -(B*L^2) + -(B*L^2) by ring,Real.exp_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => t.glue u u p p i i
end Transfer

theorem tot_eq (k : ℕ) : FHG.Fin.tot A k = mass ((Aᵀ * A)^k) := by
  simp [FHG.Fin.tot,mass,Matrix.mulVec,dotProduct]

#print axioms Transfer.doubling
#print axioms Transfer.close
end FH.O10
