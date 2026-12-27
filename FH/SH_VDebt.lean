/-
  The extra bound on second-level wall data in CubeField is paid
  once per tile and tends to zero by E14.
-/
import FH.SH_VFace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def atParent (n : ℕ) (T : FH.Tile) : K3 := cubeAt T.f n (T.k1/2) (T.k2/2)
def debt (n : ℕ) (l : FluxSys_D) (k : K3) : ℝ :=
  ∑ T ∈ tilesAt (n+1), if atParent n T = k then 8 * (2^(n+1) * l T ^ 2) else 0

theorem at_mem {n : ℕ} {T : FH.Tile} (h : T ∈ tilesAt (n+1)) : atParent n T ∈ cubes n := by
  obtain ⟨-,h1,h2⟩ := FHE.mem_ta.1 h
  rw [pow_succ] at h1 h2
  exact cubeAt_mem (by omega) (by omega)

theorem debt_nn (n : ℕ) (l : FluxSys_D) (k : K3) : 0 ≤ debt n l k :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem debt_sum (n : ℕ) (l : FluxSys_D) :
    ∑ k : Cx n, debt n l (key k) = 8 * ∑ T ∈ tilesAt (n+1), 2^(n+1)*l T ^ 2 := by
  rw [← key_sum,Finset.mul_sum]
  unfold debt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T hT => by simp [at_mem hT]

theorem debt_pay (l : FluxSys_D) {n : ℕ} {T : FH.Tile} (h : T ∈ tilesAt (n+1)) :
    wt n * (4^(n+1) * |l T|)^2 ≤ debt n l (atParent n T) := by
  have z : wt n * (4^(n+1) * |l T|)^2 = 8 * (2^(n+1)*l T ^ 2) := by
    rw [mul_pow,sq_abs,wt,pow_succ (4:ℝ) n,pow_succ (2:ℝ) n,mul_pow,← pow_mul,mul_comm n, pow_mul]
    have e : ((4:ℝ)^2)^n = 8^n * 2^n := by rw [← mul_pow];norm_num
    rw [e]
    field_simp
    ring
  rw [z]
  have y := Finset.single_le_sum
    (f := fun T' => if atParent n T' = atParent n T then 8 * (2^(n+1) * l T' ^ 2) else 0)
    (fun _ _ => by dsimp only; split_ifs <;> positivity) h
  simp only at y
  exact y

theorem debt_lim {l : FluxSys_D} (h : FH.E14 l) :
    Tendsto (fun n => ∑ k : Cx n, debt n l (key k)) atTop (𝓝 0) := by
  obtain ⟨-,α,A,hα,-,ha⟩ := h
  have hbd : ∀ n : ℕ, ∑ T ∈ tilesAt n, 2^n*l T ^ 2 ≤ A * 2^(-(α*n)) := by
    intro n
    have e := Finset.single_le_sum (f := fun j : ℕ =>
      (2:ℝ)^(α*j) * ∑ T ∈ tilesAt j, 2^j*l T ^ 2)
      (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact e.trans (ha _)
  have hm := (((FHE.decay hα).comp (tendsto_add_atTop_nat 1)).const_mul A).const_mul 8
  rw [mul_zero,mul_zero] at hm
  refine squeeze_zero (fun n => Finset.sum_nonneg fun k _ => debt_nn _ _ _) (fun n => ?_) hm
  rw [debt_sum]
  exact mul_le_mul_of_nonneg_left (hbd (n+1)) (by norm_num)

#print axioms debt_pay
#print axioms debt_lim
end FH.QG.SH.VF
