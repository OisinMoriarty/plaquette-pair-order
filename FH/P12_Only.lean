/- Near a face, the opposite half-space is automatic. No order on simultaneous clock ties is used here. -/
import FH.P12_Cover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

theorem Fits.enter (h : Fits W V T) (hh : hit W V (FH.pt u)) (hl : live V u)
    (hw : Wide V) (hn : |nrm T.f (FH.pt u)-facePlane V T.f| ≤ 4)
    (hi : interior V T.f u) : u.In V := by
  have hp := h.in_plane hh hl
  rw [Node.In,site_mem]
  have ht : 16 ≤ V.t1-V.t0 := by rw [Box.t1];linarith [hw.t]
  cases he : T.f <;>
    simp only [he,axisOf,interior,dist,nrm,inw,facePlane,FH.pt,lo,R12.hi] at hp hn hi
  · exact ⟨⟨⟨hi,(shortly hw.x).1 hn⟩,hp.2.1 (by decide)⟩,hp.2.2 (by decide)⟩
  · exact ⟨⟨⟨(shortly hw.x).2 hn,hi⟩,hp.2.1 (by decide)⟩,hp.2.2 (by decide)⟩
  · exact ⟨⟨hp.1 (by decide),hi,(shortly hw.y).1 hn⟩,hp.2.2 (by decide)⟩
  · exact ⟨⟨hp.1 (by decide),(shortly hw.y).2 hn,hi⟩,hp.2.2 (by decide)⟩
  · exact ⟨⟨hp.1 (by decide),hp.2.1 (by decide)⟩,by linarith,by linarith [abs_le.mp hn]⟩
  · exact ⟨⟨hp.1 (by decide),hp.2.1 (by decide)⟩,by linarith [abs_le.mp hn],by linarith⟩

theorem Fits.leaves (h : Fits W V T) (hh : hit W V (FH.pt u)) (hl : live V u)
    (hi : ¬interior V T.f u) : faceOut V u = T.f := by
  have hp := h.in_plane hh hl
  have ht : V.t0 < V.t1 := by rw [Box.t1];linarith [V.hlen]
  unfold faceOut
  cases he : T.f <;>
    simp only [he,axisOf,interior,dist,nrm,inw,facePlane,FH.pt,lo,R12.hi] at hp hi
  all_goals norm_num at hp
  all_goals split_ifs <;> first | rfl | omega | linarith

#print axioms Fits.enter
#print axioms Fits.leaves
end FH.QG.SH.MF.Tr.R12
