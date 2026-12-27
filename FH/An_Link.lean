/-
Connect the unaltered torus estimate at its use site to the corrected graph lift.
-/
import FH.An_Even
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical

variable {d J : ℕ} {G : FHG.Graph} {P : Params} {H : ℝ≥0∞} {rk : FHG.RankRule}
  {g r₀ rm Ct ct : ℝ} {y : FHG.Fld} {Φ : FHG.MPot}

theorem rec_eq (h : THist) (rk : FHG.RankRule) : h.rec' rk = rootedTest h rk := rfl

theorem representative (rk : FHG.RankRule) (G : FHG.Graph) (v : Fin G.E → Site × ℝ)
    (d J : ℕ) (w : Word) (fl : FreeList) :
    (THist.mk d J w (shifted G v) fl).rec' rk = (THist.mk d J w G fl).rec' rk :=
  translated rk G v d J w fl

theorem comparison : FHGR.U.C25 rk P H g y Φ r₀ rm Ct ct d J ↔
    TestBound Rooted window rk P H g y Φ r₀ rm Ct ct d J := by
  have c : FHGR.U.C25 rk P H g y Φ r₀ rm Ct ct d J ↔
      TestBound (fun _ => True) rootedTest rk P H g y Φ r₀ rm Ct ct d J :=
    ⟨fun h G Fl b _ f => h G Fl b f, fun h G Fl b f => h G Fl b trivial f⟩
  exact c.trans corrected_iff

theorem flags_balanced (hg : FHGR.U.GraphOkT d J G)
    {Fl : List FHG.Flag} {F : FHG.Flag} {u : ℝ} {v : FHG.V3}
    (h : FHG.FlagsOkT r₀ rm d J Fl) (hf : F ∈ Fl) (hr : 256 ≤ r₀)
    (hu : u ∈ Set.Icc F.r (2*F.r)) (hv : v ∈ FHG.cubeS (1/8) u) (ph : Phase)
    (rk : FHG.RankRule) :
    let Q := FHG.cand ph F.x u v
    let L := liftG d J G
    ((FHG.capsOf rk Q L).map fun a => a.u.dpar).sum =
      (∑ i, if (L.node i).In Q then (L.node i).dpar else 0) ∧
    ((FHG.capsOf rk Q L).map fun a => a.u.dn).sum =
      (∑ i, if (L.node i).In Q then (L.node i).dn - (L.node i).src else 0) :=
  balance hg.toGraphOkT (placed h hf (hr.trans (h.scale F hf).1) hu hv ph) rk

#print axioms rec_eq
#print axioms representative
#print axioms comparison
#print axioms flags_balanced
end FHG.Anchor

