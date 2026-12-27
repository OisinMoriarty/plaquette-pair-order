/-
A fixed action on a pinned face can be read using its tile alone. Its normal coordinate is already determined and it cannot be on a grid time plane.
-/
import FH.C8_Rim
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
variable {Pal : Palette} {l : Face → ℝ}

def select (W : Box) (r : Record) : Record := { r with acts := old W r }

theorem on_select (hW : W.OnLattice) (hs : 0 < W.L1 ∧ 0 < W.L2) (ht : T ∈ tilesAt T.j)
    (h : ∀ b ∈ r.acts, b.f = T.f → Align W b ∧ b.foot = faceFoot b.f b.u.x b.t ∧ b.t ≠ W.t0) :
    onTile W (select W r) T = onTile W r T := by
  simp only [onTile,select,old,List.filter_filter]
  refine List.filter_congr fun b hb => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have su := tile_sub hW T.f T.j T.k1 T.k2 (mem_tilesAt_D.mp ht).2.1 (mem_tilesAt_D.mp ht).2.2
  refine and_iff_left_of_imp fun m => ?_
  obtain ⟨a,e,n⟩ := h b hb m.1
  exact a.inside hs.1 hs.2 e n (by rw [m.1];exact su m.2)

namespace Fit
variable (g : Fit c Q V k)
local notation "Wo" => (cell Q V k u)
include g

theorem lower_ne (hu : ∀ i, u i < 2^k) (ht : Q.t0 < t) (hm : t ∉ Sm3 (grid Q V k)) :
    t ≠ (Wo).t0 := by
  rw [(c0 Q V k u).2.2]
  intro e
  by_cases h : u 2 = 0
  · rw [h,g.Z0] at e
    exact ht.ne e.symm
  exact hm ⟨u 2,⟨Nat.pos_of_ne_zero h,hu 2⟩,by dsimp only;rw [unitR];exact e.symm⟩

theorem align_old (hu : ∀ i, u i < 2^k) (h : Rim (2^k) u b.f)
    (hg : QG.SH.B.Good Q b) : Align Wo b := by
  obtain ⟨hx,hy,-⟩ := c0 Q V k u
  obtain ⟨ex,ey,-⟩ := g.ends hu
  have hw := hg.2.2.2.2.2
  unfold Align
  generalize b.f = F at h hw ⊢
  cases F <;> simp only [Rim,axis,QG.SH.B.pos,Bool.false_eq_true,if_false,if_true] at h hw ⊢
  · rw [hx,h,g.X0];exact hw
  · rw [ex,h,g.XN];exact hw
  · rw [hy,h,g.Y0];exact hw
  · rw [ey,h,g.YN];exact hw

end Fit

namespace Mesh
variable (g : Mesh P c Q V k)
local notation "Wo" => (cell Q V k u)
include g

theorem old_rim (hu : ∀ i, u i < 2^k) (hr : Regular Pal P Q lam l)
    (ha : ∀ b ∈ lam.acts, b.t ∉ Sm3 (grid Q V k)) (h : Rim (2^k) u T.f) (ht : T ∈ tilesAt T.j) :
    onTile Wo (select Wo lam) T = onTile Wo lam T := by
  refine on_select (g.small hu).lat (g.toFit.space hu) ht ?_
  intro b hb hf
  have hg := QG.SH.B.good_half hr.wf hb (hr.half _ hb)
  exact ⟨g.toFit.align_old hu (hf.symm ▸ h) hg,hg.2.2.2.2.1,
    g.toFit.lower_ne hu hg.1.2.1 (ha _ hb)⟩

theorem old_contact (hu : ∀ i, u i < 2^k) (hd : Hops (coreBox V k hk) d)
    (hr : X.CoreRec P a ω v V k hk (d.rcd ts)) (h : Touch k u T.f) (ht : T ∈ tilesAt T.j) :
    onTile Wo (select Wo (C8.outer d ts)) T = onTile Wo (C8.outer d ts) T := by
  refine on_select (g.small hu).lat (g.toFit.space hu) ht ?_
  intro b hb hf
  obtain ⟨ho,hl,_,_,he,_⟩ := out_data hd hr.2.2.2.wf hb
  refine ⟨g.toFit.align_out hu (hf.symm ▸ h) ho,he,
    g.toFit.lower_ne hu (g.toFit.tight.2.2.1.trans hl) ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact g.axis hr i

end Mesh
end FH.C8
#print axioms FH.C8.Mesh.old_contact
