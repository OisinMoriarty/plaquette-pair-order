/-
FH.An_Rule. Local divergence and parity survive at every translated node in the central three-by-three-by-three copies.
-/
import FH.An_Incident
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000

theorem copied (h : FHG.GraphOkT d J G) (p : Rooted G) {a : Copy} (ha : a ∈ cps 1)
    (v : Fin G.N) : FHG.LocalRule (liftWindow d J G) (ix G a v) := by
  let L := liftWindow d J G
  have f (b : Bool) := ends h p ha v b (fun i => (L.edge i).ne) (fun i => (G.edge i).ne)
    (fun j i => (step_pair d J G j i).2.2.2)
  have g (b : Bool) := ends h p ha v b (fun i => (L.edge i).pe) (fun i => (G.edge i).pe)
    (fun j i => (step_pair d J G j i).2.2.1)
  have u : (L.node (ix G a v)).dn - (L.node (ix G a v)).src =
      (G.node v).dn - (G.node v).src ∧ (L.node (ix G a v)).dpar = (G.node v).dpar := by
    dsimp [L];rw [at_index,if_pos (in_two ha)]
    cases G.node v <;> exact ⟨rfl,rfl⟩
  have k := h.rule v
  refine ⟨(congrArg₂ (· - ·) (f true) (f false)).trans (k.1.trans u.1.symm),?_⟩
  rw [Finset.sum_add_distrib]
  have z := k.2
  rw [Finset.sum_add_distrib] at z
  exact (congrArg₂ (· + ·) (g true) (g false)).trans (z.trans u.2.symm)

theorem at_central (h : FHG.GraphOkT d J G) {a : Copy} (ha : a ∈ cps 1)
    (v : Fin G.N) : FHG.LocalRule (liftWindow d J (anchorG G)) (ix G a v) :=
  copied (ok_raw h) (rooted G) ha v
#print axioms copied
#print axioms at_central
end FHG.Anchor
