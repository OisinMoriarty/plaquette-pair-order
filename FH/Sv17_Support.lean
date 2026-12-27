/-
FH.Sv17_Support. A half-action counted by a tile must originate in its strip. Temporal tiles get no half-actions.
-/
import FH.Sv17_Near
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

theorem in_strip {S : Finset Site} (hf : ∀ i, (fl.2.2 i).ok S) (i : Fin fl.1)
    (ha : a ∈ piece R fl i) (h : inc R T a = true) :
    move fl i ∧ cell fl i ∈ strip R T := by
  have hg : a ∈ halves R fl := by
    rw [halves_eq]
    exact List.mem_flatMap.mpr ⟨i,by simp,ha⟩
  obtain ⟨_,_,_,_,f,_,ft,atF⟩ := W.half_ok hf hg
  obtain ⟨m,eq,c₁,c₂⟩ := near i ha
  obtain ⟨af,hp⟩ := of_decide_eq_true h
  refine ⟨m,?_⟩
  rw [ft,af,eq] at hp
  rw [af] at f atF
  cases e : T.f <;> simp only [e,Face.temporal,faceFoot,Tile.region,strip,
    Finset.mem_product] at f atF hp ⊢
  · rw [atF] at c₁
    exact ⟨⟨Finset.mem_Icc.mpr c₁,in_band c₂ hp.1⟩,in_clock hp.2⟩
  · rw [atF] at c₁
    exact ⟨⟨Finset.mem_Icc.mpr c₁,in_band c₂ hp.1⟩,in_clock hp.2⟩
  · rw [atF] at c₂
    exact ⟨⟨in_band c₁ hp.1,Finset.mem_Icc.mpr c₂⟩,in_clock hp.2⟩
  · rw [atF] at c₂
    exact ⟨⟨in_band c₁ hp.1,Finset.mem_Icc.mpr c₂⟩,in_clock hp.2⟩
  · contradiction
  · contradiction

#print axioms in_strip
end FH.Sv17
