/-
Estimates on a rectangular elementary piece of a free wall.
-/
import FH.C8_RectPrefix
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
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}


abbrev Idx (n : ℕ) := Fin (2^n)
def dotTile (f : Face) (i j : Idx n) : Tile := ⟨f,n,i,j⟩

theorem loose_mem (hf : Loose k u f) : u ∈ skin (2^k) := by
  obtain ⟨i,rfl|rfl⟩ := QG.SH.B.repr f
  · exact (mem_seams.mp ((loose_fh i).mp hf)).1
  · exact (free_iff _ _ _|>.mp ((loose_fl i).mp hf)).2.2

structure Law (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ)
    (F : Fin 3 → N3 → ℤ) (A : ℝ) : Prop extends Mesh P c Q V k where
  fit : Pal.Fits P.B
  slots : 2 * (P.B^2 + 16) ≤ Pal.N
  A0 : 0 ≤ A
  smallA : A * (2 * (P.B : ℝ))^2 ≤ 1
  bound : Bound P Q V k A F

namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H

theorem lim (hf : Loose k u f) :
    |mean P Wo f.temporal (F (axis f) (plane u f))| ≤ A := by
  have hx := H.bound u (loose_mem hf) f
  have ht : (f.temporal = true) = (axis f = 2) := by cases f <;> decide
  have hs : 0 < size V k := by linarith [H.bs,H.b8]
  rw [mean, abs_div, excess, show (Wo).s = size V k from rfl, abs_of_nonneg (sq_nonneg (size V k)),
    div_le_iff₀ (by positivity)]
  simp only [ht]
  exact hx

theorem nq (hu : u ∈ skin (2^k)) :
    NQ Wo c.k₀ (dep P V k) (unit P V k) := H.small (mem_skin.mp hu).1
theorem gap1 (hu : u ∈ skin (2^k)) (i : Idx (dep P V k)) :
    xp Wo (dep P V k) i + 16 ≤ xp Wo (dep P V k) (i+1) := by
  have he := (dir (H.nq hu) .tlo).1.1.gap _ i.isLt
  change (xp _ _ _ : ℝ) + _ ≤ xp _ _ _ at he
  exact_mod_cast (show (xp Wo (dep P V k) i : ℝ) + 16 ≤
    xp Wo (dep P V k) (i+1) by linarith [H.r8])
theorem gap2 (hu : u ∈ skin (2^k)) (i : Idx (dep P V k)) :
    yp Wo (dep P V k) i + 16 ≤ yp Wo (dep P V k) (i+1) := by
  have he := (dir (H.nq hu) .tlo).1.2.gap _ i.isLt
  change (yp _ _ _ : ℝ) + _ ≤ yp _ _ _ at he
  exact_mod_cast (show (yp Wo (dep P V k) i : ℝ) + 16 ≤
    yp Wo (dep P V k) (i+1) by linarith [H.r8])

theorem anchors (hf : Loose k u f) :
    |anchor P Wo f (F (axis f) (plane u f))| ≤ A := by
  rw [anchor, oriented]; split
  · exact H.lim hf
  · rw [abs_neg]; exact H.lim hf

theorem elem (hf : Loose k u f) (i j : Idx (dep P V k)) :
    |(target P Wo (F (axis f) (plane u f)) (dotTile f i j) : ℝ) -
      (if f.temporal then P.ν * ((dotTile f i j).sites Wo).card else 0)| ≤ 3 := by
  let x := mean P Wo f.temporal (F (axis f) (plane u f))
  let D := unit P V k
  have e := target_error (T := dotTile f i j) (H.nq (loose_mem hf)).lat
    (show 0 < (Wo).s from (show 0 < size V k by linarith [H.bs,H.b8])) i.isLt j.isLt P (F (axis f) (plane u f))
  have h1 : |x * D^2| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D)]
    exact (mul_le_mul (H.lim hf) (pow_le_pow_left₀ (by linarith [H.r8] : 0 ≤ unit P V k) H.unit_bound.2.le 2)
      (sq_nonneg _) H.A0).trans H.smallA
  change |(_ : ℝ) - (x * D^2 + if f.temporal then _ else _)| ≤ 2 at e
  rw [abs_le] at e h1 ⊢
  constructor <;> linarith

theorem lateral (hf : Loose k u f) (ht : f.temporal = false) (i j : Idx (dep P V k)) :
    (target P Wo (F (axis f) (plane u f)) (dotTile f i j)).natAbs ≤ 3 := by
  have e := H.elem hf i j
  rw [ht, if_neg (by decide), sub_zero] at e
  rw [abs_le] at e
  have e' : (-3 : ℤ) ≤ target P Wo (F (axis f) (plane u f)) (dotTile f i j) ∧
      target P Wo (F (axis f) (plane u f)) (dotTile f i j) ≤ 3 := by exact_mod_cast e
  omega

end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.lateral


