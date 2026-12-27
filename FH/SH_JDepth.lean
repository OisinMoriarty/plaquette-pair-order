/-
  Choose a terminal depth adapted to both the patch scale and its distance to the parent boundary.
-/
import FH.SH_JMargin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}

def reach (ξ : ℝ) := max 4 (16/ξ)

theorem reach_pos (ξ : ℝ) : 0 < reach ξ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

structure DepthOK (ξ d r : ℝ) (m : ℕ) : Prop where
  low : 2*(2:ℝ)^m ≤ 2*r
  high : 2*r ≤ reach ξ * (2:ℝ)^m
  room : 22 + 2*((2^m:ℕ):ℝ) ≤ ξ*d

theorem choose_depth (hξ : 0 < ξ) (hd : 64/ξ ≤ d) (hr : 1 ≤ r) (hu : r ≤ d) :
    ∃ m, DepthOK ξ d r m := by
  rw [div_le_iff₀ hξ] at hd
  obtain ⟨m,hl,hh⟩ := exists_nat_pow_near (x:=min r (ξ*d/4)) (y:=(2:ℝ))
    (le_min hr (by nlinarith)) one_lt_two
  rw [pow_succ] at hh
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hl
  refine ⟨m,by linarith,?_,?_⟩
  · unfold reach
    rw [max_mul_of_nonneg _ _ (by positivity)]
    rcases min_lt_iff.mp hh with h|h
    · exact le_max_of_le_left (by linarith)
    · apply le_max_of_le_right
      rw [div_mul_eq_mul_div,le_div_iff₀ hξ]
      nlinarith
  · push_cast
    nlinarith

def Patch.box (h : B.Sized r) (hd : DepthOK ξ d r m) : Tr.Patch :=
  ⟨B.along,B.tall,2*r,m,(Patch.size h).1,(Patch.size h).2,hd.low⟩

#print axioms choose_depth
end FH.QG.SH.Avg
