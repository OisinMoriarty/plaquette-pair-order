/-
FH.E9_Strong. Convergence of action and pairing under strong L² convergence.
-/
import FH.E9_Minimize
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {S : ℕ → V → V} {φ : ℕ → V → ℝ} {m : ℝ}

def Strong (U : Set V) (S : ℕ → V → V) (P : V → V) :=
  Tendsto (fun n => Real.sqrt (en U fun x => S n x - P x)) atTop (𝓝 0)

theorem strong_of (a : ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en U fun x => S n x - P x) ≤ ε) :
    Strong U S P := by
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  obtain ⟨N,b⟩ := a (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (b n hn).trans_lt (half_lt_self he)

theorem Strong.square (a : Strong U S P) :
    Tendsto (fun n => en U fun x => S n x - P x) atTop (𝓝 0) := by
  unfold Strong at a
  simpa only [Real.sq_sqrt (en_nn _ _),zero_pow (by decide : 2 ≠ 0)] using a.pow 2

theorem Strong.ip_zero (a : Strong U S P) (b : ∀ n, L2v U (S n)) (c : L2v U P)
    (g : L2v U J) :
    Tendsto (fun n => ip U J (fun x => S n x - P x)) atTop (𝓝 0) := by
  have ht := Tendsto.const_mul (Real.sqrt (en U J)) a
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => cs g ((b n).sub c)) ht

theorem Strong.inner (a : Strong U S P) (b : ∀ n, L2v U (S n)) (c : L2v U P)
    (g : L2v U J) : Tendsto (fun n => ip U J (S n)) atTop (𝓝 (ip U J P)) := by
  have h := (a.ip_zero b c g).add_const (ip U J P)
  rw [zero_add] at h
  exact h.congr (fun n => by rw [ip_sub g (b n) c,sub_add_cancel])

theorem Strong.cost (a : Strong U S P) (b : ∀ n, L2v U (S n)) (c : L2v U P)
    (h : Law C F A t L) : Tendsto (fun n => action U F (S n)) atTop (𝓝 (action U F P)) := by
  have d := (a.ip_zero b c (h.apply₂ c)).const_add (action U F P)
  rw [add_zero] at d
  have e := d.add (a.square.const_mul (L+1))
  rw [mul_zero,add_zero] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le d e (fun n => (h.bounds c (b n)).1)
    (fun n => (h.bounds c (b n)).2)

theorem Strong.change (h : Strong U S P) (G : V → V) :
    Strong U (fun n x => S n x + G x) (fun x => P x + G x) := by
  unfold Strong
  simp only [add_sub_add_right_eq_sub]
  exact h

#print axioms Strong.cost
#print axioms Strong.inner
end FHE.Interior
