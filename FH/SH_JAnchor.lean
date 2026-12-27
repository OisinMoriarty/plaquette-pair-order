/-
  A finite common set of possible integer origins for all translations of a patch.
-/
import FH.SH_JRound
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

namespace Patch

open Classical in
def basis (B : Patch) (Q : Box) (ξ : ℝ) :=
  ((FH.QG.SH.MF.Tr.grid 0 Q.L1 Q.L1 Q.L1).filter fun z => ∃ V, B.Inside V Q.s (ξ*Q.s) ∧ B.origin V = z).image
    (rot B.dir)

theorem size_basis (h : Exact Q) (B : Patch) (ξ : ℝ) :
    (((B.basis Q ξ).image (rot B.dir)).card:ℝ) ≤ Q.s^3 := by
  classical
  unfold basis
  refine (Nat.cast_le (α:=ℝ)).mpr (Finset.card_image_le.trans
    (Finset.card_image_le.trans (Finset.card_filter_le _ _))) |>.trans_eq ?_
  rw [grid_card,Nat.cast_mul,Nat.cast_mul,h.s1]
  ring

theorem belongs (h : Exact Q) (hu : 20 ≤ ξ*Q.s) (hd : 0 ≤ B.dt)
    (hi : B.Inside V Q.s (ξ*Q.s)) : B.index V ∈ B.basis Q ξ := by
  classical
  refine Finset.mem_image.mpr ⟨B.origin V,Finset.mem_filter.mpr ⟨?_,V,hi,rfl⟩,rfl⟩
  obtain ⟨x₁,x₂,y₁,y₂,t₁,t₂⟩ := hi
  rw [grid_mem]
  simp only [origin,Prod.fst_zero,Prod.snd_zero,zero_add,Int.le_floor,Int.floor_lt,
    Int.cast_zero,Int.cast_natCast,h.s1]
  refine ⟨?_,?_,?_,?_,by linarith,by linarith⟩
  · exact_mod_cast (show 0 ≤ (V.x1:ℝ)+B.x by linarith)
  · exact_mod_cast (show (V.x1:ℝ)+B.x < Q.L1 by rw [h.s1];linarith [Nat.cast_nonneg (α:=ℝ) B.w])
  · exact_mod_cast (show 0 ≤ (V.x2:ℝ)+B.y by linarith)
  · exact_mod_cast (show (V.x2:ℝ)+B.y < Q.L1 by rw [h.s1];linarith [Nat.cast_nonneg (α:=ℝ) B.h])

end Patch

#print axioms Patch.belongs
#print axioms Patch.size_basis
end FH.QG.SH.Avg
