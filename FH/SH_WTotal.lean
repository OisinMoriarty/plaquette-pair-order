/-
  The face-layer sum is geometric for every positive sigma, uniformly in all spacings between the rectangles.
-/
import FH.SH_WClass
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
variable {ι : Type} {P : Params} {σ : ℝ}

def seriesC (σ : ℝ) := (2:ℝ)^σ / (2^σ-1)

theorem series_le (hs : 0 < σ) : 1 ≤ seriesC σ := by
  have p := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hs
  unfold seriesC
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem series_add (hs : 0 < σ) : seriesC σ + 2^σ = seriesC σ * 2^σ := by
  have p := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hs
  have q : (2:ℝ)^σ-1 ≠ 0 := by linarith
  have he : seriesC σ * (2^σ-1) = 2^σ := div_mul_cancel₀ _ q
  linarith

theorem mesh_series (hs : 0 < σ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (mesh i:ℝ)^σ ≤ seriesC σ * (mesh n:ℝ)^σ := by
  induction n with
  | zero =>
    simpa using le_mul_of_one_le_left (by positivity : 0 ≤ (mesh 0:ℝ)^σ) (series_le hs)
  | succ n ih =>
    have eq : (mesh (n+1):ℝ)^σ = 2^σ * (mesh n:ℝ)^σ := by
      rw [mesh_succ];push_cast;rw [Real.mul_rpow (by norm_num) (by positivity)]
    rw [Finset.sum_range_succ,eq]
    refine (add_le_add ih le_rfl).trans_eq ?_
    rw [← add_mul,series_add hs,mul_assoc]

def collar (σ : ℝ) := 1228800 * seriesC σ

theorem Boxes.total_le (t : Boxes ι) (h : t.Fits P F) (hs : 0 < σ) (Q : Box)
    (hw : (mesh n:ℝ) ≤ w) :
    (t.profile σ h).total n Q ≤ (collar σ * t.area w) * w^σ := by
  change ∑ i ∈ Finset.range (n+1), t.layer σ i Q ≤ _
  have h₁ : ∀ i ∈ Finset.range (n+1),
      t.layer σ i Q ≤ (1228800*t.area w) * (mesh i:ℝ)^σ := by
    intro i hi
    have hl : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h' : (mesh i:ℝ) ≤ mesh n := by exact_mod_cast mesh_mono hl
    exact (t.layer_le σ i Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (t.area_mono (h'.trans hw))
        (by norm_num : (0:ℝ) ≤ 1228800)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum]
  have hp := zero_le_one.trans (series_le hs)
  have h₂ := (mesh_series hs n).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hw hs.le) hp)
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1228800) (t.area_nn w))).trans_eq ?_
  unfold collar;ring

#print axioms Boxes.total_le
end FH.QG.SH.MF
