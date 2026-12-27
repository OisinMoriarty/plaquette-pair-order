/-
Routing swap parity at zero particle charge. A growing connected set may
accept one new vertex at a cost of one edge, carrying the vertex bit back
to its attached neighbour. Thus no extra edge for each path is counted.
-/
import FH.Wire_Routing
import FH.Wire_Swap
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

variable {X Y : Finset (Sl d)} {j : Fin J} {u v : Sl d}

def atS (j : Fin J) (x : Sl d) (p : ZMod 2) := atV (.ps x j : MkB d J) (0,p)

def Ready (G : Finset (MkB d J)) (j : Fin J) (X : Finset (Sl d)) : Prop :=
  ∀ p : Sl d → ZMod 2, (∑ x ∈ X, p x) = 0 →
    Route G ∅ (∑ x ∈ X, atS j x (p x)) (X.card-1)

theorem single_ready (G : Finset (MkB d J)) (j : Fin J) (u : Sl d) :
    Ready G j {u} := by
  intro p hp
  rw [Finset.sum_singleton] at hp ⊢
  rw [hp,show atS j u 0 = 0 from map_zero _]
  exact (zero_route G).convert (Finset.empty_subset _) rfl (Nat.zero_le _)

theorem grow (hy : Ready G j Y) (hu : u ∈ Y) (hv : v ∉ Y)
    (hu' : MkB.ps u j ∈ G) (hv' : MkB.ps v j ∈ G) (he : nbS d u v) :
    Ready G j (insert v Y) := by
  intro p hp
  let p' : Sl d → ZMod 2 := fun x => p x + if u = x then p v else 0
  rw [Finset.sum_insert hv] at hp ⊢
  have hsum : (∑ x ∈ Y, p' x) = 0 := by
    unfold p'
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hu,add_comm]
    exact hp
  have hl : (∑ x ∈ Y, atS j x (p' x)) =
      (∑ x ∈ Y, atS j x (p x)) + atS j u (p v) := by
    have h (x : Sl d) : atS j x (p' x) = atS j x (p x) + if u = x then atS j x (p v) else 0 := by
      unfold p' atS
      split_ifs
      · rw [← map_add]; rfl
      · rw [add_zero,add_zero]
    simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hu]
  have hs : Route G ∅ (atS j v (p v) - atS j u (p v)) 1 :=
    route_one hu' hv' (.cross u v j he) (0,p v) (Finset.empty_subset _)
  have hh := hy p' hsum
  rw [hl] at hh
  refine (hh.add hs).convert (Finset.empty_subset _) (by abel) ?_
  rw [Finset.card_insert_of_notMem hv]
  have hc := Finset.card_pos.mpr (show Y.Nonempty from ⟨u,hu⟩)
  omega

theorem cross_boundary (hc : FH.PE.CnX (nbS d) X) (hy : Y ⊆ X) (hne : Y.Nonempty) (hneq : Y ≠ X) :
    ∃ u ∈ Y, ∃ v ∈ X, v ∉ Y ∧ nbS d u v := by
  by_contra! hn
  apply hneq
  refine Finset.Subset.antisymm hy ?_
  obtain ⟨x,hx⟩ := hne
  intro y h
  have hh := hc.2 x (hy hx) y h
  clear h
  induction hh with
  | refl => exact hx
  | tail h h' ih => exact Classical.by_contradiction fun h₀ => hn _ ih _ h'.2.1 h₀ h'.2.2

theorem parity_tree (hc : FH.PE.CnX (nbS d) X) (hG : ∀ x ∈ X, MkB.ps x j ∈ G) :
    Ready G j X := by
  let I := X.powerset.filter fun Y => Y.Nonempty ∧ Ready G j Y
  have hI : I.Nonempty := by
    obtain ⟨u,hu⟩ := hc.1
    exact ⟨{u},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),
      Finset.singleton_nonempty _,single_ready G j u⟩⟩
  obtain ⟨Y,hy,hm⟩ := Finset.exists_max_image I Finset.card hI
  obtain ⟨h₀,hne,h₁⟩ := Finset.mem_filter.mp hy
  by_cases he : Y = X
  · rwa [← he]
  have hsub := Finset.mem_powerset.mp h₀
  obtain ⟨u,hu,v,hv,hv',hb⟩ := cross_boundary hc hsub hne he
  have hnew : insert v Y ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hsub),Finset.insert_nonempty _ _,
      grow h₁ hu hv' (hG _ (hsub hu)) (hG _ hv) hb⟩
  have nn := hm _ hnew
  rw [Finset.card_insert_of_notMem hv'] at nn
  omega
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.parity_tree

