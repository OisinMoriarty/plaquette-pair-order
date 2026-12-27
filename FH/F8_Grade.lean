/-
F.4, summation over levels. At a residual block the cost at its
children is paid for by (2^σ-1) times the charged area. This avoids
a logarithmic loss on arbitrarily elongated boxes.
-/
import FH.F8_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

def remC (σ C K : ℝ) := 4 * (K + C) / (2^σ - 1)
def plainC (σ C K : ℝ) := K + C + 3 * remC σ C K
def dens (m C σ u : ℝ) := m + C * (u^σ/u)

theorem remC_nn {σ C K : ℝ} (p : 0 < σ) (h : 0 ≤ C) (k : 0 ≤ K) : 0 ≤ remC σ C K := by
  have := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) p)
  unfold remC;positivity

theorem plainC_nn {σ C K : ℝ} (p : 0 < σ) (h : 0 ≤ C) (k : 0 ≤ K) : 0 ≤ plainC σ C K := by
  have := remC_nn p h k
  unfold plainC; positivity

variable {σ C K m u V R : ℝ}

theorem step_num (s : 0 < σ) (h : 0 ≤ C) (k : 0 ≤ K) (t : 1 ≤ u)
    (v : 0 ≤ V) (big : V / (2*u) ≤ 2 * R) :
    K * (V/u) + (dens m C σ u * V + remC σ C K * u^σ * R) ≤
      dens m C σ (2*u) * V + remC σ C K * (2*u)^σ * R := by
  have p : 0 < u := by linarith
  have one := Real.one_le_rpow t s.le
  have a : V/u ≤ 4*R := by rw [div_le_iff₀ p];rw [div_le_iff₀ (by positivity)] at big;linarith
  have b : K * (V/u) ≤ K * u^σ * (4*R) :=
    mul_le_mul (le_mul_of_one_le_right k one) a (by positivity) (by positivity)
  have d := mul_le_mul_of_nonneg_left a (show 0 ≤ C * u^σ by positivity)
  have e : C * (u^σ/u) * V = C * u^σ * (V/u) := by ring
  have gap : remC σ C K * (2^σ - 1) = 4 * (K + C) :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) s)).ne'
  have eq := congrArg (fun a : ℝ => a * u^σ * R) gap
  dsimp only at eq
  have zero : 0 ≤ C * ((2*u)^σ/(2*u)) * V := by positivity
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) p.le] at zero
  unfold dens
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) p.le]
  linarith

theorem last_num (s : 0 < σ) (h : 0 ≤ C) (k : 0 ≤ K) (t : 1 ≤ u)
    (v : 0 ≤ V) (big : R ≤ 3 * (V/u)) :
    K * (V/u) + (dens m C σ u * V + remC σ C K * u^σ * R) ≤
      dens m (plainC σ C K) σ u * V := by
  have p : 0 < u := by linarith
  have e := remC_nn s h k
  have a : K * (V/u) ≤ K * u^σ * (V/u) := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right k (Real.one_le_rpow t s.le)) (by positivity)
  have b := mul_le_mul_of_nonneg_left big (show 0 ≤ remC σ C K * u^σ by positivity)
  unfold dens plainC
  simp only [div_eq_mul_inv] at a b ⊢
  linarith

def mesh (j : ℕ) := 2^j * b₀
theorem mesh0 : mesh 0 = b₀ := by simp [mesh]
theorem mesh_succ (j : ℕ) : mesh (j+1) = 2 * mesh j := by unfold mesh;rw [pow_succ];ring
theorem mesh_one (j : ℕ) : (1:ℝ) ≤ mesh j := by
  have : 0 < mesh j := by unfold mesh b₀; positivity
  exact_mod_cast (show 1 ≤ mesh j from this)
theorem mesh_dvd (j : ℕ) : b₀ ∣ mesh j := dvd_mul_left _ _
theorem mesh_mono {i j : ℕ} (h : i ≤ j) : mesh i ≤ mesh j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

end FH.F8
#print axioms FH.F8.step_num
#print axioms FH.F8.last_num
