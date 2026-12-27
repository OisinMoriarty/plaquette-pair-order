/-
Rounded tables on perturbed, non-square cells. The centering is the true number of sites, with oriented flux still charged per reference area.
-/
import FH.C8_Manifold
import FH.SH_BLeaves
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
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {W : Box} {P : Params} {T : Tile} {l : Record} {f : Face} {Pal : Palette}
    {G : Type} [AddCommGroup G] {N : ℤ} {p : ZMod 2}


def excess (P : Params) (W : Box) (temp : Bool) (N : ℤ) :=
  (N : ℝ) - if temp then P.ν * W.sites.card else 0
def mean (P : Params) (W : Box) (temp : Bool) (N : ℤ) := excess P W temp N / W.s^2
def anchor (P : Params) (W : Box) (f : Face) (N : ℤ) := oriented f (mean P W f.temporal N)
def pref (P : Params) (W : Box) (temp : Bool) (N : ℤ) (j i l : ℕ) :=
  excess P W temp N * i * l / ((2:ℝ)^j)^2 +
    if temp then P.ν * ((xp W j i : ℝ) - W.x1) * ((yp W j l : ℝ) - W.x2) else 0
def target (P : Params) (W : Box) (N : ℤ) (T : Tile) :=
  rd (pref P W T.f.temporal N T.j) T.k1 T.k2
theorem pref_even (P : Params) (W : Box) (temp : Bool) (N : ℤ) (j i l : ℕ) :
    pref P W temp N (j+1) (2*i) (2*l) = pref P W temp N j i l := by
  simp only [pref, xp, yp, xplane_even_D, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 1
  ring

theorem pref_root (P : Params) (temp : Bool) (N : ℤ) (W : Box) :
    pref P W temp N 0 1 1 = N := by
  cases temp <;> simp [pref, excess, xp, yp, xplane, Box.sites]
  ring

theorem target_root (P : Params) (N : ℤ) (f : Face) (W : Box) :
    target P W N ⟨f,0,0,0⟩ = N := by
  simp only [target, rd, mx, zero_add, pref_root, round_intCast]
  simp [pref, xp, yp, xplane]

theorem target_error (hw : W.OnLattice) (ws : 0 < W.s)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) (P : Params) (N : ℤ) :
    |(target P W N T : ℝ) - (mean P W T.f.temporal N * T.width W ^ 2 +
      if T.f.temporal then P.ν * (T.sites W).card else 0)| ≤ 2 := by
  have he : mx (pref P W T.f.temporal N T.j) T.k1 (T.k1+1) T.k2 (T.k2+1) =
      mean P W T.f.temporal N * T.width W ^ 2 + if T.f.temporal then P.ν * (T.sites W).card else 0 := by
    unfold mx pref mean Tile.width
    cases hf : T.f.temporal
    · simp only [Bool.false_eq_true, if_false, add_zero, Nat.cast_add, Nat.cast_one]; field_simp; ring
    · rw [tile_card hw hf h1 h2]
      simp only [if_true, Nat.cast_add, Nat.cast_one]
      field_simp; ring
  rw [← he]
  exact mx_round _ _ _ _ _

theorem target_children (P : Params) (W : Box) (N : ℤ) (T : Tile) :
    target P W N T = ∑ c, target P W N (child T c) := by
  have he (i : ℕ) : 2*i + 1 + 1 = 2*(i+1) := by omega
  simp [target, child, kid, Fin.sum_univ_four, rd, mx, he, pref_even]
  abel
structure Leaf (Pal : Palette) (P : Params) (W : Box) (l : Record)
    (N : ℤ) (p : ZMod 2) (T : Tile) : Prop where
  lat : T.f.temporal = false → StdLateral Pal W l T
  tem : T.f.temporal = true → StdTemporal Pal W (if T.f = .tlo then l.wlo else l.whi) T
  n : valAt Letter.n W l T = target P W N T
  par : valAt Letter.par W l T = paint p T

theorem anchor_error (hw : W.OnLattice) (hs : 0 < W.s) (hl : ∀ a ∈ l.acts, a.f.temporal = false)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j)
    (hn : valAt Letter.n W l T = target P W N T) :
    |flux P W l T - anchor P W T.f N * T.width W^2| ≤ 4 := by
  rw [actual_flux hl, hn, anchor]
  have he := abs_le.1 (target_error hw hs h1 h2 P N)
  unfold oriented
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem for_all (hw : W.OnLattice) (hs : 0 < W.s) (hl : ∀ a ∈ l.acts, a.f.temporal = false)
    (he : FeetOn W l)
    (h : ∀ T ∈ tilesAt (lastLevel P.B W.s), T.f = f → Leaf Pal P W l N p T) :
    RegFace Pal P W l f (anchor P W f N) ∧ amount Letter.n W l f = N ∧ amount Letter.par W l f = p := by
  have hn (T : Tile) := add_down (valAt Letter.n W l) (target P W N)
    (val_children hw _ _) (target_children _ _ _)
    (fun t ht hf => (h t ht hf).n) (T := T)
  have hp (T : Tile) := add_down (valAt Letter.par W l) (paint p)
    (val_children hw _ _) (paint_children _) (fun t ht hf => (h t ht hf).par) (T := T)
  refine ⟨⟨fun h0 T hT hf => (h _ hT hf).lat (by rw [hf]; exact h0), fun h0 T hT hf => ?_,
      fun T hT hf => ?_⟩, ?_, ?_⟩
  · rw [← hf]; exact (h _ hT hf).tem (by rw [hf]; exact h0)
  · obtain ⟨hj, ht⟩ := mem_allTiles hT
    obtain ⟨-, h1, h2⟩ := mem_tilesAt_D.1 ht
    rw [← hf]; exact anchor_error hw hs hl h1 h2 (hn T hj h1 h2 hf)
  · rw [← val_root he, hn _ (by simp) (by simp) (by simp) rfl, target_root P N f W]
  · rw [← val_root he, hp _ (by simp) (by simp) (by simp) rfl]
    simp [paint]

end Wall
end FH.C8
#print axioms FH.C8.Wall.for_all
