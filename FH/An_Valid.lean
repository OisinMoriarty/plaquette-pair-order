/-
FH.An_Valid. Preservation of admissibility, the exact density and the kernel without tests.
-/
import FH.An_Kind
import FH.R4_Refl5
import FH.U_GStmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {G : FHG.Graph} {d J : ℕ}

theorem red_head (h : FHG.GraphOkT d J G) (i : Fin G.E) :
    redT d ((anchorG G).edge i).hd₀.1 = (G.node (G.edge i).hd).site := by
  obtain ⟨x,y,_⟩ := h.ends i
  have k := (FH.R4.red_iff.mp (x.trans (FH.R4.bx_red (h.dom _).1).symm))
  rw [← y,FH.R4.red_iff]
  simp only [anchorG,anchorEdge, Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  exact ⟨by convert dvd_neg.mpr k.1 using 1; ring,by convert dvd_neg.mpr k.2 using 1; ring⟩

theorem ok_raw (h : FHG.GraphOkT d J G) : FHG.GraphOkT d J (anchorG G) := by
  refine ⟨h.dom,h.lab,kind h,?_,h.src,h.inc,h.dist,h.rule⟩
  intro i
  obtain ⟨_,_,⟨k,a⟩,⟨l,b⟩⟩ := h.ends i
  refine ⟨FH.R4.bx_red (h.dom _).1,red_head h i,⟨0,?_⟩,l-k,?_⟩
  · simp [anchorG,anchorEdge]
  simp only [anchorG,anchorEdge,Int.cast_sub]
  rw [a,b]
  ring

theorem ok (h : FHGR.U.GraphOkT d J G) : FHGR.U.GraphOkT d J (anchorG G) :=
  ⟨ok_raw h.toGraphOkT,h.noiso,h.base⟩

theorem same_weight (P : Params) (g : ℝ) (y : FHG.Fld) (Φ : FHG.MPot)
    (d J : ℕ) (G : FHG.Graph) (w : Word) (fl : FreeList) :
    weightT P g y Φ ⟨d,J,w,anchorG G,fl⟩ = weightT P g y Φ ⟨d,J,w,G,fl⟩ := rfl

theorem same_partition (P : Params) (g : ℝ) (y : FHG.Fld) (Φ : FHG.MPot)
    (d J : ℕ) (G : FHG.Graph) :
    ZT P g y Φ d J (anchorG G) (fun _ => 1) = ZT P g y Φ d J G (fun _ => 1) := by
  unfold ZT
  rw [same_edge]
  rfl

#print axioms ok
#print axioms same_weight
#print axioms same_partition
end FHG.Anchor
