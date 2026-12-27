/-
The seven tests for matched records. The implication uses separation
only in its source. Applying it in the other direction gives the full
pointwise equivalence with no prior regularity assumption.
-/
import FH.P84S_Gaps
import FH.P84S_Bad
open scoped ENNReal
noncomputable section
namespace FH.P84S.Motion

variable {m : Motion} {Q : Box} {P : Params} {H : ℝ≥0∞} {r r' : Record}

lemma tile_sum (m : Motion) {B : ℕ} {α : Type} [AddCommMonoid α] {g g' : Tile → α}
    (he : ∀ T ∈ allTiles B Q, g' (m.tile T) = g T) :
    ∑ T ∈ allTiles B (m.box Q), g' T = ∑ T ∈ allTiles B Q, g T := by
  symm
  exact Finset.sum_bij' (fun T _ => m.tile T) (fun T _ => m.tile T)
    (fun _ h => m.tile_all h) (fun _ h => m.tile_all (Q:=Q) h)
    (fun _ h => m.tile_inv h) (fun _ h => m.tile_inv h) (fun T h => (he T h).symm)

namespace Walls
variable (h : m.Walls r r') (ha : Admitted P H Q r)
include h ha

theorem second : test2 P (tol₀ P) (m.box Q) r' := by
  have hs := ha.2.2.2.1
  unfold test2 at hs ⊢
  convert hs using 2
  have ht : ∀ T ∈ tilesAt (lastLevel P.B Q.s), T ∈ allTiles P.B Q := by
    intro T hT
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_self _),hT⟩
  symm
  exact Finset.sum_bij' (fun T _ => m.tile T) (fun T _ => m.tile T)
    (fun _ u => m.tile_at u) (fun _ u => m.tile_at u)
    (fun _ u => m.tile_inv (ht _ u)) (fun _ u => m.tile_inv (ht _ u))
    (fun T u => (h.kp ha (ht T u)).symm)

theorem fifth {c : Tol} (hs : test5 P c H Q r) : test5 P c H (m.box Q) r' := by
  unfold test5 at hs ⊢
  convert hs using 2
  refine m.tile_sum fun T hT => ?_
  rw [h.flux_eq ha hT]
  cases m.t.rev
  · rfl
  · simp only [if_true,neg_div,hfun,neg_sq,abs_neg]
    rfl

theorem sixth {c : Tol} (hs : test6 P c H Q r) : test6 P c H (m.box Q) r' := by
  classical
  constructor
  · intro T hT hb
    have t : T ∈ allTiles P.B Q := hT
    have ht : m.tile T ∈ allTiles P.B Q := m.tile_all t
    have he := h.bad ha ht c.h
    rw [m.tile_inv t] at he
    exact hs.1 (m.tile T) ht (he.mp hb)
  · have e := hs.2
    rw [Finset.sum_filter] at e ⊢
    convert e using 1
    refine m.tile_sum fun T hT => ?_
    simp only [h.bad ha hT c.h]
    rfl

theorem seventh {c : Tol} (hs : test7 P c H Q r) : test7 P c H (m.box Q) r' := by
  classical
  unfold test7 at hs ⊢
  rw [Finset.sum_filter] at hs ⊢
  convert hs using 1
  refine m.tile_sum fun T hT => ?_
  rw [h.kp ha hT]
  rfl

theorem transfer : Admitted P H (m.box Q) r' := by
  obtain ⟨a,_,b,d,f⟩ := ha.2.2
  refine ⟨h.formed ha.1,List.filter_eq_nil_iff.mpr ?_,h.first a,h.second ha,h.third b,
    h.fourth d,fun hs => ?_⟩
  · intro z hz; simp [h.halves' z hz]
  · obtain ⟨e,g,i⟩ := f hs
    exact ⟨h.fifth ha e,h.sixth ha g,h.seventh ha i⟩

omit ha in
theorem admitted_iff : Admitted P H Q r ↔ Admitted P H (m.box Q) r' :=
  ⟨h.transfer,fun e => by simpa only [box_box] using h.symm.transfer e⟩

end Walls
end FH.P84S.Motion
#print axioms FH.P84S.Motion.Walls.second
#print axioms FH.P84S.Motion.Walls.fifth
#print axioms FH.P84S.Motion.Walls.sixth
#print axioms FH.P84S.Motion.Walls.seventh
#print axioms FH.P84S.Motion.Walls.admitted_iff
