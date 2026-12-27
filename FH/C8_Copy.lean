/-
On a rim face the realized shell measurements agree with the original record restricted to a displaced rectangle.
-/
import FH.C8_Clip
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

def cut {ι : Type} (s : Finset ι) (p q : ι → ℝ) (W : Box) (T : Tile) :=
  rc s p q (west W T) (east W T) (south W T) (north W T)

structure CopyR (Q : Box) (lam : Record) (W : Box) (w : Record) (f : Face) : Prop where
  sub : W.sites ⊆ Q.sites
  lat : W.OnLattice
  act : ∀ T ∈ tilesAt T.j, T.f = f → onTile W w T = onTile W lam T
  time : f.temporal = true → ∀ x ∈ W.sites, QF.wf f w x = QF.wf f lam x
  half : ∀ a ∈ w.acts, a.f.temporal = false

theorem sites_cut (hl : W.OnLattice) (ht : T ∈ tilesAt T.j) (hf : T.f.temporal = true)
    (hs : W.sites ⊆ Q.sites) :
    T.sites W = cut Q.sites (fun x => x.1) (fun x => x.2) W T := by
  ext x
  rw [cut,QF.rc,mem_filter,sites_iff hl ht hf]
  have h := sites_iff (x:=x) hl ht hf
  obtain ⟨f,j,a,b⟩ := T
  rw [region_eq,Set.mem_prod,Set.mem_Ico,Set.mem_Ico] at h ⊢
  exact (and_iff_right_of_imp (fun he => hs (mem_filter.mp (h.mpr he)).1)).symm

namespace CopyR
variable (h : CopyR Q lam W w T.f)
include h
theorem lateral (ht : T ∈ tilesAt T.j) (hf : T.f.temporal = false) (P : Params) :
    flux P W w T = ∑ i ∈ cut (itA lam.acts T.f) (p1 lam.acts) (p2 lam.acts) W T, wA lam.acts i := by
  have e : flux P W w T = flux P W lam T := by
    rw [flux_lat P _ _ hf,flux_lat P _ _ hf,h.act _ ht rfl]
  rw [e]
  exact fl_lat P _ lam hf T.j T.k1 T.k2

theorem count (ht : T ∈ tilesAt T.j) :
    KP W w T = (cut (itA lam.acts T.f) (p1 lam.acts) (p2 lam.acts) W T).card := by
  rw [KP,h.act _ ht rfl]
  exact kp_lat W lam T.f T.j T.k1 T.k2

theorem temporal (ht : T ∈ tilesAt T.j) (hf : T.f.temporal = true) (P : Params) :
    flux P W w T = ∑ x ∈ cut Q.sites (fun x => x.1) (fun x => x.2) W T,
      wS P T.f (QF.wf T.f lam) x := by
  have H : flux P W w T = ∑ x ∈ T.sites W, wS P T.f (QF.wf T.f w) x := by
    obtain ⟨f,j,a,b⟩ := T
    rw [fl_tem P W w hf h.half,← site_rc]
  rw [H,← sites_cut h.lat ht hf h.sub]
  exact sum_congr rfl fun x hx => by rw [wS,wS,h.time hf _ (mem_filter.mp hx).1]
end CopyR

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem copies (hu : u ∈ skin (2^k)) (hw : Ends Q C lam d W₀)
    (hf : Rim (2^k) u f) (h : Moves k u Wo E) : CopyR Q lam Wo (layer Wo rr W₀ E) f := by
  have m := (mem_skin.mp hu).1
  have ss := (g.toFit.shell_sub hu).1
  refine ⟨ss,(g.small m).lat,fun T ht he => g.on_rim hu h (he.symm ▸ hf) ht,?_,
    fun _ hb => g.layer_lat hu hb⟩
  intro ht x hx
  cases f <;> try contradiction
  · have hj : u 2 = 0 := hf
    change W₀ (Wo).t0 x = lam.wlo x
    rw [(c0 Q V k u).2.2,hj,g.toFit.Z0]
    exact hw.w0 _ (ss hx)
  · have hj : u 2+1 = 2^k := hf
    change W₀ (Wo).t1 x = lam.whi x
    rw [(g.toFit.ends m).2.2.2,hj,g.toFit.ZN]
    exact hw.w1 _ (ss hx)

end Scene
end FH.C8
#print axioms FH.C8.Scene.copies
