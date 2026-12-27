/-
Support of the event tags and station tags, including the wrap from
J-1 to 0 and the station of an event at an integer time.
-/
import FH.Wire_Batch
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
namespace Batch
variable (B : Batch b ε hor d J)
variable {x : Sl d} {j : Fin J}

theorem ps_cell {l : ℤ} (hz : (x,tj J (l-1)) ∈ B.Z ∨ (x,tj J l) ∈ B.Z) :
    (MkB.ps x (tj J l)).cell ∈ SZr d J B.Z := by
  rw [station]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change (x,tj J (l-1)) ∈ B.Z ∨ nxt (x,tj J (l-1)) 2 ∈ B.Z
  simp only [nxt,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    if_false,tj_add,sub_add_cancel]
  exact hz

theorem touched (k : B.I) (hx : x ∈ B.X k) : (x,tj J ⌊B.ω.2 k⌋) ∈ B.Z := by
  have h := B.cfg.2.1.1 k
  have hl : 0 ≤ ⌊B.ω.2 k⌋ := Int.floor_nonneg.mpr h.1.le
  have hu : ⌊B.ω.2 k⌋ < J := by exact_mod_cast (Int.floor_le _).trans_lt h.2
  refine B.cfg.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨k,hx,?_⟩⟩)
  unfold slabS
  rw [FH.R5.tj_real hl hu,mul_one,mul_one]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem anchor_cell (k : B.I) (hx : x ∈ B.X k) :
    (MkB.ps x (B.lev k)).cell ∈ SZr d J B.Z := by
  apply B.ps_cell
  have h := level B.χ (B.ω.2 k)
  rcases (show lvl B.χ (B.ω.2 k) = ⌊B.ω.2 k⌋ ∨
      lvl B.χ (B.ω.2 k) - 1 = ⌊B.ω.2 k⌋ by omega) with he|he
  · right
    rw [he]
    exact B.touched k hx
  · left
    rw [he]
    exact B.touched k hx

theorem unit_cell (k : B.I) (hx : x ∈ B.X k) :
    (B.A k x).cell ∈ SZr d J B.Z := by
  refine cell_SZ (x:=x) (B.t k).2.1 (B.t k).2.2 (fun j hj => ?_)
  exact B.cfg.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨k,hx,hj⟩⟩)

theorem event_unit (k : B.I) (hx : x ∈ B.X k) : B.A k x ∈ B.G := by
  refine Finset.mem_filter.mpr ⟨?_,B.unit_cell k hx⟩
  unfold mkB
  dsimp only
  refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,?_⟩))
  rw [dif_pos (B.t k).2]
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inl (Finset.mem_insert_self ..))))) )⟩

theorem event_anchor (k : B.I) (hx : x ∈ B.X k) : MkB.ps x (B.lev k) ∈ B.G := by
  refine Finset.mem_filter.mpr ⟨?_,B.anchor_cell k hx⟩
  unfold mkB
  dsimp only
  refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,?_⟩))
  rw [dif_pos (B.t k).2]
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inl (Finset.mem_insert.mpr (.inr (Finset.mem_singleton_self _))))))))⟩
end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.event_anchor

