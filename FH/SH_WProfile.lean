/-
  Separate the field energy from the volume charged to each dyadic level. Both can be measured on the original box.
-/
import FH.SH_WMinimum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {σ V : ℝ}

def scale (σ : ℝ) (n : ℕ) := (mesh n:ℝ)^σ/(mesh n:ℝ)

def Subcost (f : Box → ℝ) := ∀ {Q : Box} {u : ℕ} (p : Panel Q u),
  ∑ i ∈ p.I, f (p.B i) ≤ f Q

structure Profile (P : Params) (F : Tilt G) (σ : ℝ) where
  e : Box → ℝ
  d : ℕ → Box → ℝ
  enn : ∀ Q, 0 ≤ e Q
  dnn : ∀ n Q, 0 ≤ d n Q
  sube : Subcost e
  subd : ∀ n, Subcost (d n)
  test : ∀ n Q, Block Q (mesh n) →
    (∃ b, n3 b ≤ 1 ∧ Flat P F Q b ∧ n3 b^2 * Q.vol ≤ e Q) ∨ scale σ n * Q.vol ≤ d n Q

theorem scale_nn (σ : ℝ) (n : ℕ) : 0 ≤ scale σ n := by unfold scale; positivity

theorem scale_step (hs : 0 ≤ σ) (n : ℕ) : scale σ n ≤ 2 * scale σ (n+1) := by
  unfold scale
  rw [mesh_succ]
  push_cast
  have p := mesh_one n
  exact twice (by linarith) (by linarith) le_rfl hs

theorem scale_pos (hs : 0 ≤ σ) (n : ℕ) : (mesh n:ℝ)⁻¹ ≤ scale σ n := by
  unfold scale
  rw [← one_div]
  exact div_le_div_of_nonneg_right (Real.one_le_rpow (mesh_one n) hs) (Nat.cast_nonneg _)

namespace Profile
variable {P : Params} (f : Profile P F σ)

def total (n : ℕ) (Q : Box) := ∑ i ∈ Finset.range (n+1), f.d i Q

theorem total_nn (n : ℕ) (Q : Box) : 0 ≤ f.total n Q :=
  Finset.sum_nonneg fun _ _ => f.dnn _ _

theorem total_succ (n : ℕ) (Q : Box) :
    f.total (n+1) Q = f.total n Q + f.d (n+1) Q :=
  Finset.sum_range_succ _ _

theorem total_zero (Q : Box) : f.total 0 Q = f.d 0 Q := by simp [total]

theorem sum_le (n : ℕ) : Subcost (f.total n) := by
  intro Q u p
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => f.subd i p

def expense (A B C : ℝ) (n : ℕ) (Q : Box) :=
  P.p * Q.vol + A * f.e Q + B * (scale σ n * Q.vol) + C * f.total n Q

theorem expense_sub {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (n : ℕ) :
    Subcost (f.expense A B C n) := by
  intro Q u p
  unfold expense
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,p.dv.vol]
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (f.sube p) ha)) le_rfl)
    (mul_le_mul_of_nonneg_left (f.sum_le n p) hc)

end Profile

#print axioms Profile.expense_sub
end FH.QG.SH.MF
