/- Orientation, the crossing parameter, and its localization for a short line segment. -/
import FH.P12_Span
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

def dist (V : Box) (f : Face) (z : V3) := inw f * (nrm f z - facePlane V f)
def side (s : ℝ) : ℤ := if 0 < s then 1 else 0
def jump (V : Box) (f : Face) (x y : V3) := side (dist V f x) - side (dist V f y)

def along (x y : V3) (s : ℝ) : V3 :=
  (x.1+s*(y.1-x.1),x.2.1+s*(y.2.1-x.2.1),x.2.2+s*(y.2.2-x.2.2))

def ratio (V : Box) (f : Face) (x y : V3) := dist V f x / (dist V f x-dist V f y)

open Classical in
theorem seg (V : Box) (T : Tile) (x y : V3) :
    segCross V T x y =
    if tang T.f (along x y (ratio V T.f x y)) ∈ T.region V then jump V T.f x y else 0 := by
  have e (s t : ℝ) : (if 0 < s ∧ t ≤ 0 then (1:ℤ) else if s ≤ 0 ∧ 0 < t then -1 else 0) =
      side s - side t := by
    by_cases h : 0 < s <;> by_cases ht : 0 < t <;> simp [side,h,ht]
    split_ifs <;> linarith
  simp only [segCross,along,ratio,jump,dist,e]

theorem jump_bound (V : Box) (f : Face) (x y : V3) :
    |jump V f x y| ≤ 1 := by unfold jump side;split_ifs <;> decide

theorem ratio_valid (h : jump V f u₁ v₁ ≠ 0) :
    0 ≤ ratio V f u₁ v₁ ∧ ratio V f u₁ v₁ ≤ 1 ∧
    |dist V f u₁| ≤ |dist V f v₁ - dist V f u₁| := by
  unfold jump side at h
  unfold ratio
  split_ifs at h with h₁ h₂
  · simp at h
  · have hp : 0 < dist V f u₁ - dist V f v₁ := by linarith
    exact ⟨div_nonneg h₁.le hp.le,(div_le_one hp).mpr (by linarith),
      by rw [abs_of_pos h₁,abs_of_nonpos (by linarith)];linarith⟩
  · have hp : dist V f u₁ - dist V f v₁ < 0 := by linarith
    exact ⟨div_nonneg_of_nonpos (le_of_not_gt h₁) hp.le,(div_le_iff_of_neg hp).mpr (by linarith),
      by rw [abs_of_nonpos (le_of_not_gt h₁),abs_of_pos (by linarith)];linarith⟩
  simp at h

#print axioms seg
#print axioms ratio_valid
end FH.QG.SH.MF.Tr.R12
