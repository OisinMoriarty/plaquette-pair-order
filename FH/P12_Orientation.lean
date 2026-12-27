/- Algebraic bounds for the cap contribution in the same orientation as the geometric segment. -/
import FH.P12_Cap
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

theorem cap_le (hw : Fits W V T) (hg : GraphOk Q G) (rk : RankRule) (e : Fin G.E) :
    |cap rk V T G e| ≤ 1 := by
  have h := hg.lab e
  rw [cap_eq hw hg]
  unfold registered
  split_ifs <;> rw [abs_le] <;> omega

theorem jump_out (ha : u.In V) (hb : ¬v.In V) (hf : faceOut V v = f) :
    jump V f (FH.pt u) (FH.pt v) = 1 := by
  have h₁ := member ha f
  have h₂ := outsider hb hf
  unfold interior at h₁ h₂
  rw [jump,side,side,if_pos h₁,if_neg h₂,sub_zero]

theorem jump_in (ha : ¬u.In V) (hb : v.In V) (hf : faceOut V u = f) :
    jump V f (FH.pt u) (FH.pt v) = -1 := by
  have h₁ := outsider ha hf
  have h₂ := member hb f
  unfold interior at h₁ h₂
  rw [jump,side,side,if_neg h₁,if_pos h₂,zero_sub]

theorem cap_zero (hw : Fits W V T) (hg : GraphOk Q G)
    (hj : jump V T.f (FH.pt (tail G e)) (FH.pt (head G e)) = 0) (rk : RankRule) :
    cap rk V T G e = 0 := by
  rw [cap_eq hw hg]
  split_ifs with hc hh
  · have ht : ¬(tail G e).In V := fun h => hc (iff_of_true h hh)
    have ho : faceOut V (tail G e) ≠ T.f := fun h =>
      by have := jump_in ht hh h;omega
    simp [registered,ho]
  · have ht : (tail G e).In V := by
      by_contra h;exact hc (iff_of_false h hh)
    have ho : faceOut V (head G e) ≠ T.f := fun h => by have := jump_out ht hh h;omega
    simp [registered,ho]
  · rfl

theorem back_short (h : Short u v) : Short v u :=
  ⟨by rw [abs_sub_comm];exact h.x,by rw [abs_sub_comm];exact h.y,by rw [abs_sub_comm];exact h.t⟩

theorem near_both (h : Short u v)
    (hj : jump V f (FH.pt u) (FH.pt v) ≠ 0) :
    |nrm f (FH.pt u)-facePlane V f| ≤ 4 ∧ |nrm f (FH.pt v)-facePlane V f| ≤ 4 :=
  ⟨jump_near h hj,jump_near (back_short h) (fun he => hj (by
    rw [jump] at he ⊢;omega))⟩

#print axioms cap_zero
#print axioms cap_le
end FH.QG.SH.MF.Tr.R12
