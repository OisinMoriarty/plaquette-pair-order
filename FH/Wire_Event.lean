/-
The event route consists of its physical spokes plus a horizontal particle
and swap flow. Its remaining station charge is the jump of the failed label.
-/
import FH.Wire_Station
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

abbrev U (k : B.I) := (B.X k).image (B.A k)
abbrev value (k : B.I) := ∑ x ∈ B.X k, atV (B.A k x) (B.dp k x)
abbrev jump (k : B.I) := ∑ x : Sl d, atV (.ps x (B.lev k) : MkB d J) (B.gap k x)
abbrev fee (k : B.I) := (∑ x ∈ B.X k, B.S k x) + B.R k

theorem spokes (k : B.I) : Route B.G (B.U k)
    (∑ x ∈ B.X k, (atV (B.A k x) (B.dp k x) - atV (.ps x (B.lev k)) (B.dp k x)))
      (∑ x ∈ B.X k, B.S k x) := by
  rw [U,← Finset.biUnion_singleton]
  refine route_sum fun x hx => ?_
  exact route_one (B.event_anchor k hx) (B.event_unit k hx) (.spoke _ _ _ _ _ _)
    (B.dp k x) (Finset.singleton_subset_iff.mpr (by simp))

theorem across (hD : D.Good) (k : B.I) : Route B.G ∅
    (∑ x ∈ B.X k, atV (.ps x (B.lev k)) (B.dt k x)) (B.R k) :=
  horizontal (d:=d) (l:=(B.ω.1.2.1 k).1) hD (B.cfg.1.off k) (B.nz k)
    (fun _ hx => B.event_anchor k hx)

theorem letter (hD : D.Good) (k : B.I) :
    Route B.G (B.U k) (B.value k + B.jump k) (B.fee k) := by
  refine ((B.spokes k).add (B.across hD k)).convert Finset.subset_union_left ?_ le_rfl
  have hj : B.jump k = ∑ x ∈ B.X k, atV (.ps x (B.lev k) : MkB d J) (B.gap k x) :=
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [B.off k _ hx,map_zero]).symm
  rw [hj,value,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : B.dt k x = B.dp k x + B.gap k x :=
    split_change hD b ε hor d _ _ _
  rw [he,map_add]
  abel

theorem all_letters (hD : D.Good) :
    Route B.G (Finset.univ.biUnion B.U)
      ((∑ k, B.value k) + ∑ k, B.jump k) (∑ k, B.fee k) := by
  rw [← Finset.sum_add_distrib]
  exact route_sum fun k _ => B.letter hD k

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.all_letters

