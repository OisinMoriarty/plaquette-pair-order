/-
FH.An_Place. All placements used by a flag at scale at least 256 are inside the checked window, even across seams.
-/
import FH.An_Emb
import FH.An_Flux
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

theorem placed (h : FHG.FlagsOkT r₀ rm d J Fl) (hf : F ∈ Fl) (hr : 256 ≤ F.r)
    (hu : u ∈ Set.Icc F.r (2*F.r)) (hv : v ∈ FHG.cubeS (1/8) u) (ph : Phase) :
    Inner d J (FHG.cand ph F.x u v) := by
  obtain ⟨hd,hj⟩ := room h hf
  obtain ⟨l1,h1,l2,h2,lt,ht⟩ := h.dom F hf
  intro a ha
  obtain ⟨hs,ts,te⟩ := ha
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hs
  refine ⟨window_site ph.o.1 ph.up1 hr hd l1 h1 hu hv.1 hs.1.1 hs.1.2,
    window_site ph.o.2 ph.up2 hr hd l2 h2 hu hv.2.1 hs.2.1 hs.2.2,?_⟩
  obtain ⟨h0,h3⟩ := hu
  have z : -(1/8*u) ≤ v.2.2 ∧ v.2.2 ≤ 1/8*u := hv.2.2
  simp only [FHG.cand,Box.t1,if_pos (show 0 < u by linarith)] at ts te
  constructor <;> linarith

theorem balance (hg : FHG.GraphOkT d J G) (u : Inner d J Q) (rk : FHG.RankRule) :
    let L := liftWindow d J (anchorG G)
    ((FHG.capsOf rk Q L).map fun a => a.u.dpar).sum =
      (∑ v, if (L.node v).In Q then (L.node v).dpar else 0) ∧
    ((FHG.capsOf rk Q L).map fun a => a.u.dn).sum =
      (∑ v, if (L.node v).In Q then (L.node v).dn - (L.node v).src else 0) := by
  have z := rule_inner (ok_raw hg) (rooted G) u
  exact ⟨(caps_par (lab (ok_raw hg)) rk Q).trans (graph_par z).symm,
    (caps_dn (lab (ok_raw hg)) rk Q).trans (graph_dn z).symm⟩

#print axioms placed
#print axioms balance
end FHG.Anchor
