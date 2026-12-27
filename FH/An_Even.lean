/-
FH.An_Even. Uniform elimination of the dangling-cap parity defect for all station-only graphs on the torus.
-/
import FH.An_Place
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
variable {Fl : List FHG.Flag} {F : FHG.Flag} {r₀ rm u : ℝ} {v : FHG.V3}

theorem station_all (st : ∀ i, (G.node i).isPhys = false) (d J : ℕ)
    (i : Fin (liftWindow d J (anchorG G)).N) :
    let w := (liftWindow d J (anchorG G)).node i
    w.dpar = 0 ∧ w.dn - w.src = 0 := by
  rcases lift_cases (anchorG G) i with h|⟨c,j,z,h⟩
  · rw [h,last]
    exact ⟨rfl,sub_self _⟩
  rw [h,at_index,if_pos z]
  change (shNode d J c (G.node j)).dpar = 0 ∧
      (shNode d J c (G.node j)).dn - (shNode d J c (G.node j)).src = 0
  have q := st j
  cases hx : G.node j with
  | station => exact ⟨rfl,sub_self _⟩
  | phys => rw [hx] at q; contradiction

theorem no_odd (hg : FHG.GraphOkT d J G) (st : ∀ i, (G.node i).isPhys = false)
    (w : Inner d J Q) (rk : FHG.RankRule) :
    let caps := FHG.capsOf rk Q (liftWindow d J (anchorG G))
    (caps.map fun a => a.u.dpar).sum = 0 ∧ (caps.map fun a => a.u.dn).sum = 0 := by
  obtain ⟨eqp,eqn⟩ := balance hg w rk
  refine ⟨eqp.trans (Finset.sum_eq_zero ?_),eqn.trans (Finset.sum_eq_zero ?_)⟩
  · intro i _
    exact ite_eq_right_iff.mpr (fun _ => (station_all st d J i).1)
  · intro i _
    exact ite_eq_right_iff.mpr (fun _ => (station_all st d J i).2)

theorem station_tests (hg : FHG.GraphOkT d J G) (st : ∀ i, (G.node i).isPhys = false)
    (h : FHG.FlagsOkT r₀ rm d J Fl) (hf : F ∈ Fl) (hr : 256 ≤ r₀)
    (hu : u ∈ Set.Icc F.r (2*F.r)) (hv : v ∈ FHG.cubeS (1/8) u) (ph : Phase)
    (rk : FHG.RankRule) :
    let T := FHG.cand ph F.x u v
    let caps := FHG.capsOf rk T (liftWindow d J (anchorG G))
    (caps.map fun a => a.u.dpar).sum = 0 ∧ (caps.map fun a => a.u.dn).sum = 0 :=
  no_odd hg st (placed h hf (hr.trans (h.scale F hf).1) hu hv ph) rk

#print axioms station_all
#print axioms no_odd
#print axioms station_tests
end FHG.Anchor
