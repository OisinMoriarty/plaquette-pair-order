/-
FH.E9_Separated. A finite sequence of disjoint cubes in separated annuli.
-/
import FH.E9_Oscillation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}

theorem floor_count (hs : 0 < s) (b : 64*s ≤ R) :
    ∃ n : ℕ, R ≤ 128*s*n ∧ 64*s*n ≤ R := by
  let n := ⌊R/(64*s)⌋₊
  have g : 1 ≤ R/(64*s) := by rwa [one_le_div (by positivity)]
  have p : (1:ℝ) ≤ n := by exact_mod_cast (Nat.floor_pos.mpr g)
  have a := (div_lt_iff₀ (by positivity : 0 < 64*s)).mp (Nat.lt_floor_add_one (R/(64*s)))
  have l := (le_div_iff₀ (by positivity : 0 < 64*s)).mp (Nat.floor_le (zero_le_one.trans g))
  refine ⟨n,?_,?_⟩
  · have e := mul_le_mul_of_nonneg_left p hs.le
    change R < ((n:ℝ)+1)*(64*s) at a
    linarith only [a,e]
  · rw [mul_comm]; exact l

theorem row_sep (hs : 0 < s) (o : Fin N → V)
    (a : ∀ i, 4*s+8*s*(i.val:ℝ) ≤ dist (o i) x)
    (b : ∀ i, dist (o i) x < 4*s+8*s*(i.val:ℝ)+s) :
    ∀ i j : Fin N, i ≠ j → Disjoint (Qs (3*s) (o i)) (Qs (3*s) (o j)) := by
  have g {i j : Fin N} (h : i < j) : 3*s+3*s ≤ dist (o i) (o j) := by
    have t : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith only [mul_le_mul_of_nonneg_left t hs.le,a j,b i,
      dist_triangle_left (o j) x (o i),hs]
  intro i j h
  rw [box_ball,box_ball]
  apply Metric.ball_disjoint_ball
  rcases lt_or_gt_of_ne h with c|c
  · exact g c
  · rw [dist_comm]; exact g c

theorem row (hs : 0 < s) (b : 64*s ≤ R) (T : V → Prop)
    (w : ∀ a, 4*s ≤ a → a+s ≤ R/8 → ∃ y ∈ Qs (a+s) x, y ∉ Qs a x ∧ T y) :
    ∃ (N : ℕ) (o : Fin N → V), R ≤ 128*s*N ∧
      (∀ i, dist (o i) x ≤ R/8) ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (Qs (3*s) (o i)) (Qs (3*s) (o j))) ∧
      ∀ i, T (o i) := by
  obtain ⟨N,hN,e⟩ := floor_count hs b
  have d (i : Fin N) : 4*s+8*s*(i.val:ℝ)+s ≤ R/8 := by
    have l : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
    linarith only [e,mul_le_mul_of_nonneg_left l hs.le,hs]
  choose o h k a using fun i => w _ (le_add_of_nonneg_right (by positivity)) (d i)
  have c := fun i => box_mem.mp (h i)
  exact ⟨N,o,hN,fun i => (c i).le.trans (d i),
    row_sep hs o (fun i => le_of_not_gt (fun h => k i (box_mem.mpr h))) c,a⟩

#print axioms row
end FHE.Interior
