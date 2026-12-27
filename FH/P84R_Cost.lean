/-
Price conversion for a marked slab. The strip comparison uses the
pressure bound on both signs. The gain conversion never depends on
epsilon, height, number of tests, or graph.
-/
import FH.P84R_Durations
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {p Cp c B C₂ σ γ s : ℝ} {L b n f k : ℕ}

def surface (L : ℕ) (σ : ℝ) := (L:ℝ)^(2+σ)
def power (L : ℕ) (γ : ℝ) := (L:ℝ)^(3-2*γ)
def gain (k : ℕ) (c : ℝ) := c/((8*(k:ℝ))^3*64)
def plainExtra (s σ C₂ : ℝ) := |C₂| * s^(2+σ)+1/100
def perSlab (b : ℕ) (Cp C₂ : ℝ) := 8*(|C₂|+1)+6*b*Cp
def constant (b : ℕ) (Cp C₂ B : ℝ) := 44+3*perSlab b Cp C₂+B

theorem gain_pos (h : 0 < c) (a : 0 < k) : 0 < gain k c := by
  unfold gain
  positivity

theorem constant_ge (h : 0 ≤ Cp) (l : 0 ≤ B) (b C₂) : 44 ≤ constant b Cp C₂ B := by
  have r : 0 ≤ perSlab b Cp C₂ := by unfold perSlab;positivity
  unfold constant
  linarith

theorem area_le (a : 1 ≤ L) (h : 0 ≤ σ) : (L:ℝ)^2 ≤ surface L σ := by
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast a
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le l (by linarith : 2 ≤ 2+σ)

theorem extra_le (a : 1 ≤ L) (h : 0 ≤ σ) (u : 0 ≤ s) (l : s ≤ (L:ℝ)) (C₂ : ℝ) :
    plainExtra s σ C₂ ≤ (|C₂|+1)*surface L σ := by
  have r : s^(2+σ) ≤ surface L σ := Real.rpow_le_rpow u l (by linarith)
  have y : 1 ≤ (L:ℝ) := by exact_mod_cast a
  have b : 1 ≤ surface L σ := Real.one_le_rpow y (by linarith)
  unfold plainExtra
  linarith [mul_le_mul_of_nonneg_left r (abs_nonneg C₂)]

theorem volume_gap (a : 0 < b) (L : ℕ) :
    (L:ℝ)^3-8*side b L^3 ≤ 6*b*(L:ℝ)^2 ∧ 0 ≤ (L:ℝ)^3-8*side b L^3 := by
  obtain ⟨x,y⟩ := ell_bounds a L
  have z : 0 ≤ side b L := by unfold side;positivity
  have u : 2*side b L ≤ (L:ℝ) := by unfold side;exact_mod_cast x
  have d : (L:ℝ) < 2*side b L + 2*b := by unfold side;exact_mod_cast y
  have r : (L:ℝ)^2+L*(2*side b L)+(2*side b L)^2 ≤ 3*(L:ℝ)^2 := by nlinarith
  have w := mul_le_mul (show (L:ℝ)-2*side b L ≤ 2*b by linarith) r (by positivity) (by positivity)
  constructor
  · linarith
  linarith [pow_le_pow_left₀ (show 0 ≤ 2*side b L by positivity) u 3]

theorem strip_price (h : |p| ≤ Cp) (u : 0 < b) (L : ℕ) :
    8*p*side b L^3 ≤ p*(L:ℝ)^3+6*b*Cp*(L:ℝ)^2 := by
  obtain ⟨w,z⟩ := volume_gap u L
  have a : 0 ≤ Cp := (abs_nonneg p).trans h
  have v := mul_le_mul (neg_le_abs p |>.trans h) w z a
  linarith

theorem slab_price (h : |p| ≤ Cp) (u : 0 < b) (a : 1 ≤ L) (bnd : 0 ≤ σ) (C₂ : ℝ) :
    8*(p*side b L^3+plainExtra (side b L) σ C₂) ≤
      p*(L:ℝ)^3+perSlab b Cp C₂ * surface L σ := by
  have r : 0 ≤ Cp := (abs_nonneg _).trans h
  have s : side b L ≤ (L:ℝ) := by
    have y : 2*side b L ≤ (L:ℝ) := by unfold side;exact_mod_cast (ell_bounds u L).1
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  have q := extra_le a bnd (by unfold side;positivity : 0 ≤ side b L) s C₂
  have w := mul_le_mul_of_nonneg_left (area_le a bnd) (by positivity : 0 ≤ 6*b*Cp)
  unfold perSlab
  linarith [strip_price h u L]

theorem gain_power (w : (L:ℝ)/4 ≤ s) (u : 0 ≤ s)
    (a : 0 ≤ γ) (d : γ < 1/2) :
    power L γ ≤ 64 * s^(3-2*γ) := by
  have p : (4:ℝ)^(3-2*γ) ≤ 64 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num;linarith : 3-2*γ ≤ (3:ℕ))).trans ?_
    rw [Real.rpow_natCast]
    norm_num
  refine (Real.rpow_le_rpow (Nat.cast_nonneg L) (by linarith : (L:ℝ) ≤ 4*s)
    (by linarith : 0 ≤ 3-2*γ)).trans ?_
  rw [Real.mul_rpow (by norm_num) u]
  exact mul_le_mul_of_nonneg_right p (by positivity)

theorem gain_le (w : (L:ℝ)/4 ≤ s) (u : 0 ≤ s) (a : 0 ≤ γ) (d : γ < 1/2)
    (h : 0 ≤ c) (kp : 0 < k) (y : f ≤ (8*k)^3*n) :
    gain k c * f * power L γ ≤ c*n*s^(3-2*γ) := by
  have v : (f:ℝ) ≤ (8*(k:ℝ))^3*n := by exact_mod_cast y
  have b := mul_le_mul v (gain_power w u a d) (by unfold power;positivity) (by positivity)
  unfold gain
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left b h]

#print axioms volume_gap
#print axioms slab_price
#print axioms gain_le
#print axioms constant_ge
end FH.P84R
