/-
Cell cover for the actual mkB and F0B, both conventions, all torus sizes.
-/
import FH.Marks_Head
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6 Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}


def Covered (G : Finset (MkB d J)) (z : RC d J) : Prop :=
  ∃ h ∈ heads G, z ∈ band h.cell

theorem vcover (hc : cfg b ε hor d J Z ω) {x : Sl d} {j : Fin J}
    (ho : stt ω (rdt J χ j) x ≠ none)
    {i : ℤ} {β : Option (Fin 3)} (hi : (j:ℕ) - 1 ≤ i) (hi' : i ≤ (j:ℕ)) :
    Covered (kept b ε hor Z ω χ) ((x,tj J i),β) := by
  rcases read_vertex hc ho with h|⟨k,hk,h₁,h₂⟩
  · refine ⟨_,vertical_head h ho,?_⟩
    change ((x,tj J i),β) ∈ band ((x,j),none)
    rw [← tj_id j]
    apply in_band <;> omega
  · refine ⟨_,spoke_head hc k hk χ,?_⟩
    exact in_event x (ω.2 k) (by omega) (by omega)

theorem vcover_center (hc : cfg b ε hor d J Z ω) {x : Sl d} {j : Fin J}
    (ho : stt ω (rdt J χ j) x ≠ none) :
    Covered (kept b ε hor Z ω χ) ((x,j),none) := by
  rw [← tj_id j]
  exact vcover hc ho (by omega) le_rfl

set_option maxHeartbeats 2000000 in
theorem covered (hc : cfg b ε hor d J Z ω) {z : MkB d J} (hz : z ∈ kept b ε hor Z ω χ) :
    Covered (kept b ε hor Z ω χ) z.cell := by
  have hm := (Finset.mem_filter.mp hz).1
  unfold mkB at hm
  dsimp only at hm
  rcases Finset.mem_union.mp hm with hm|hm
  · obtain ⟨k,_,hm⟩ := Finset.mem_biUnion.mp hm
    rw [dif_pos (show 0 < ω.2 k ∧ ω.2 k < J from hc.2.1.1 k)] at hm
    obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hm
    refine ⟨_,spoke_head hc k hx χ,?_⟩
    change z.cell ∈ band (cellR (x,ω.2 k))
    rcases Finset.mem_union.mp hm with hm|hm
    · rcases Finset.mem_union.mp hm with hm|hm
      · rcases Finset.mem_union.mp hm with hm|hm
        · rcases Finset.mem_insert.mp hm with rfl|hm
          · exact event_self x (ω.2 k)
          · rw [Finset.mem_singleton.mp hm]
            exact event_ps x (ω.2 k) χ
        · obtain ⟨l,_,hm⟩ := Finset.mem_biUnion.mp hm
          rcases Finset.mem_insert.mp hm with rfl|hm
          · exact event_self x (ω.2 k)
          · rw [Finset.mem_singleton.mp hm]
            exact event_edge x (ω.2 k) χ _ 1 (by norm_num) le_rfl
      · split_ifs at hm
        · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hm
          exact event_edge x (ω.2 k) χ _ 1 (by norm_num) le_rfl
        · simp at hm
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hm
      exact event_edge x (ω.2 k) χ _ (if p.2 then 1 else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  · obtain ⟨⟨x,j⟩,_,hm⟩ := Finset.mem_biUnion.mp hm
    dsimp only at hm
    by_cases ho : stt ω (rdt J χ j) x = none
    · unfold rdt at ho
      rw [if_pos ho] at hm
      simp at hm
    have ho' := ho
    unfold rdt at ho
    rw [if_neg ho] at hm
    rcases Finset.mem_union.mp hm with hm|hm
    · rcases Finset.mem_insert.mp hm with rfl|hm
      · exact vcover hc ho' le_rfl (by omega)
      · rw [Finset.mem_singleton.mp hm,station]
        exact vcover hc ho' (by omega) (by omega)
    · obtain ⟨l,_,hm⟩ := Finset.mem_biUnion.mp hm
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact vcover_center hc ho'
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact vcover hc ho' le_rfl (by omega)
      · rw [Finset.mem_singleton.mp hm]
        exact vcover hc ho' (i:=(j:ℕ)+1-1) (by omega) (by omega)

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.covered

