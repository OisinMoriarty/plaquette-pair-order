/- A geometric intersection implies both ends belong to the parent graph's active edges. -/
import FH.P12_Closed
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

theorem along_flip (x y : V3) (s : ℝ) : along x y s = along y x (1-s) := by
  simp only [along,Prod.mk.injEq];exact ⟨by ring,by ring,by ring⟩

theorem along_normal (hj : jump V f u₁ v₁ ≠ 0) :
    nrm f (along u₁ v₁ (ratio V f u₁ v₁)) = facePlane V f := by
  have hh : dist V f u₁ - dist V f v₁ ≠ 0 := fun he => hj (by
    rw [jump,sub_eq_zero.mp he,sub_self])
  have ht : inw f ≠ 0 := by cases f <;> norm_num [inw]
  have he (s : ℝ) : dist V f (along u₁ v₁ s) = dist V f u₁ - s*(dist V f u₁-dist V f v₁) := by
    have hn : nrm f (along u₁ v₁ s) = nrm f u₁ + s*(nrm f v₁ - nrm f u₁) := by
      cases f <;> rfl
    unfold dist
    rw [hn]
    ring
  have hz : dist V f (along u₁ v₁ (ratio V f u₁ v₁)) = 0 := by
    rw [he,ratio,div_mul_cancel₀ _ hh,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht)

theorem Protected.segment (h : Protected Q V) (hw : Fits W V T) (hg : GraphOk Q G)
    (h₁ : segCross V T (FH.pt (tail G e)) (FH.pt (head G e)) ≠ 0) : Full Q G e := by
  classical
  rw [seg] at h₁
  split_ifs at h₁ with ht
  · have hv := hw.in_box (along_normal h₁) ((hw.geo _).mp ht)
    obtain ⟨hs,hp,-⟩ := ratio_valid h₁
    have h₀ := edges_short hg e
    refine ⟨h.node hv (q3symm (along_mem h₀ hs hp)),h.node hv ?_⟩
    rw [along_flip]
    exact q3symm (along_mem (back_short h₀) (by linarith) (by linarith))
  · contradiction

#print axioms Protected.segment
end FH.QG.SH.MF.Tr.R12
