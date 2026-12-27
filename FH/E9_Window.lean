/-
FH.E9_Window. Compact cutoffs on concentric cubes at any pair of radii.
-/
import FH.E9_Wall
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

def strip (s R : ℝ) (x : V) (i : Fin 3) (y : V) :=
  wall i (2/(R-s)) ((R+s-2*x i)/(R-s)) y *
  wall i (-(2/(R-s))) ((R+s+2*x i)/(R-s)) y

theorem strip_formula (s R : ℝ) (x : V) (i : Fin 3) (y : V) :
    strip s R x i y = step ((R+s + 2*(y i - x i))/(R-s)) *
      step ((R+s - 2*(y i - x i))/(R-s)) := by
  unfold strip wall linear
  congr 2 <;> ring

theorem strip_one (hs : s < R) (hy : y ∈ Qs s x) (i : Fin 3) : strip s R x i y = 1 := by
  have p := abs_lt.mp (hy i)
  simp only [strip_formula,step]
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hs)).mpr
    (by linarith [p.1] : 1 * (R-s) ≤ R+s+2*(y i - x i))),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hs)).mpr
    (by linarith [p.2] : 1 * (R-s) ≤ R+s-2*(y i - x i))),one_mul]

theorem strip_nz (hs : s < R) (hy : strip s R x i y ≠ 0) :
    |y i - x i| < (s+R)/2 := by
  rw [strip_formula] at hy
  have z := sub_pos.mpr hs
  apply abs_lt.mpr
  constructor
  · by_contra! h
    exact hy (mul_eq_zero_of_left
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith : R+s + 2*(y i - x i) ≤ 0) z.le)) _)
  · by_contra! h
    exact hy (mul_eq_zero_of_right _
      (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith : R+s - 2*(y i - x i) ≤ 0) z.le)))

def cutoff (s R : ℝ) (x y : V) :=
  strip s R x 0 y * strip s R x 1 y * (strip s R x 2 y * strip s R x 2 y)

theorem cutoff_one (hs : s < R) (hy : y ∈ Qs s x) : cutoff s R x y = 1 := by
  simp only [cutoff,strip_one hs hy,one_mul]

theorem cutoff_support (hs : s < R) (x : V) :
    tsupport (cutoff s R x) ⊆ Metric.closedBall x ((s+R)/2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  apply Metric.ball_subset_closedBall
  rw [←box_ball]
  have w : ∀ i, strip s R x i y ≠ 0 := by
    intro i hi
    apply hy
    fin_cases i <;> simp_all [cutoff]
  exact fun i => strip_nz hs (w i)

theorem uniform_profile :
    ∃ K : ℝ, 0 < K ∧ ∀ {s R : ℝ}, s < R → ∀ x : V,
      Profile (R-s) K (cutoff s R x) := by
  obtain ⟨B,hb,b⟩ := wall_control
  refine ⟨grow (grow (grow B)),grow_pos (grow_pos (grow_pos hb)),?_⟩
  intro s R hs x
  have hd := sub_pos.mpr hs
  have d : ∀ i, Profile (R-s) (grow B) (strip s R x i) := by
    intro i
    apply Profile.prod hd hb
    · exact b _ hd _ (le_of_eq (abs_of_pos (by positivity))) _ _
    · exact b _ hd _ (by rw [abs_neg,abs_of_pos (by positivity)]) _ _
  apply Profile.prod hd (grow_pos (grow_pos hb))
  · exact Profile.prod hd (grow_pos hb) (d 0) (d 1)
  · exact Profile.prod hd (grow_pos hb) (d 2) (d 2)

theorem cutoff_test (hs : s < R) (x : V) : Test (Qs R x) (cutoff s R x) := by
  obtain ⟨_,_,b⟩ := uniform_profile
  have t := cutoff_support hs x
  exact ⟨(b hs x).sm, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans t),
    t.trans (box_closed_in (by rw [dist_self];linarith))⟩

#print axioms uniform_profile
#print axioms cutoff_test
end FHE.Interior
