/-
New moves preserve every order and every tile test on pinned walls.
-/
import FH.C8_Scene
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (side tile_side)
theorem cut_empty (h : ∀ b ∈ L, b.f ≠ f) :
    (L.filter fun b => b.f = f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨hb,e⟩ := List.mem_filter.mp hb
  exact h b hb (of_decide_eq_true e)

theorem Moves.side (h : Moves k u W E) (hf : ¬ Loose k u f) (w : ℝ → Word) :
    QG.SH.B.side (layer W r w E) f = QG.SH.B.side (select W r) f := by
  have H := cut_empty (L:=hv W E) (f:=f) fun b hb e => hf (e ▸ h b hb)
  simp only [QG.SH.B.side,layer,recP,select,old,List.filter_append,H,List.append_nil]

theorem Moves.raw_fixed (h : Moves k u W E) (hf : ¬ Loose k u f) (w : ℝ → Word) :
    raw (layer W r w E) f = raw (layer W r w []) f := by
  have h' : Moves k u W [] := by simp [Moves,hv]
  unfold raw
  rw [h.side hf,h'.side hf]
  rfl

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem on_rim (hu : u ∈ skin (2^k)) (h : Moves k u Wo E)
    (hf : Rim (2^k) u T.f) (ht : T ∈ tilesAt T.j) :
    onTile Wo (layer Wo rr W₀ E) T = onTile Wo lam T := by
  have e : side (select Wo rr) T.f = side (select Wo lam) T.f := by
    have H := cut_empty (L:=old Wo (C8.outer d ts)) (f:=T.f) fun b hb => g.rim_only hu hf hb
    simp only [side,select,split_old,List.filter_append,H,List.append_nil]
  rw [← g.toMesh.old_rim (mem_skin.mp hu).1 g.reg g.avoid hf ht,tile_side,tile_side,h.side hf.fixed,e]

theorem on_contact (h : Moves k u Wo E) (hf : Touch k u T.f) (ht : T ∈ tilesAt T.j) :
    onTile Wo (layer Wo rr W₀ E) T = onTile Wo (C8.outer d ts) T := by
  have hi := (hf.mid g.enough).lt
  have e : side (select Wo rr) T.f = side (select Wo (C8.outer d ts)) T.f := by
    simp only [side,select,g.contact_only hf]
  rw [← g.toMesh.old_contact hi g.hd g.hr hf ht,tile_side,tile_side,h.side (hf.fixed g.enough),e]

theorem on_core (ht : Touch k u f) (h : axis f = 2) (hx : x ∈ (Wo).sites) :
    x ∈ (C).sites := by
  have m := (ht.mid g.enough).lt
  obtain ⟨⟨x0,x1⟩,y0,y1⟩ := (g.toFit.cell_x m).mp hx
  exact mem_product.mpr ⟨mem_Ico.mpr ((g.toFit.band_x (m 0) x0 x1).mpr
    (ht.2 0 (by rw [h];decide))),mem_Ico.mpr ((g.toFit.band_y (m 1) y0 y1).mpr
    (ht.2 1 (by rw [h];decide)))⟩

theorem reads (h : Moves k u Wo E) (ht : Touch k u f)
    (e : Ends Q C lam d W₀) : Reads Wo (layer Wo rr W₀ E) f d ts := by
  refine ⟨fun T hm he => g.on_contact h (he.symm ▸ ht) hm,?_,?_⟩
  · rintro rfl x hx
    have hj : u 2 = 2^k - 2 := ht.1
    change W₀ (Wo).t0 x = _
    rw [(c0 Q V k u).2.2,hj,← g.toFit.bounds.2.2.2]
    exact e.hi _ (g.on_core ht rfl hx)
  · rintro rfl x hx
    have hj : u 2 = 1 := ht.1
    change W₀ (Wo).t1 x = _
    rw [(g.toFit.ends (ht.mid g.enough).lt).2.2.2,hj,← g.toFit.bounds.2.2.1]
    exact e.lo _ (g.on_core ht rfl hx)

end Scene
end FH.C8
#print axioms FH.C8.Scene.reads
