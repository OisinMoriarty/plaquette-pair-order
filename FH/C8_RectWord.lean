/-
Actual-site words on free temporal faces. The lowest level is computed from the reference side.
-/
import FH.C8_RectLaw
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

abbrev Pair (n : ℕ) := Idx n × Idx n
def faceTile (f : Face) (q : Pair n) : Tile := dotTile f q.1 q.2
def tw (Pal : Palette) (P : Params) (W : Box) (N : ℤ) (p : ZMod 2) (T : Tile) :=
  Pal.tw (T.sites W) (target P W N T) (paint p T)

def seamWord (Pal : Palette) (P : Params) (n : ℕ) (W : Box) (N : ℤ) (p : ZMod 2) : Word :=
  fun x => if h : ∃ q : Pair n, x ∈ (faceTile .tlo q).sites W then
    tw Pal P W N p (faceTile .tlo (Classical.choose h)) x else .e

theorem dot_uniq (hw : W.OnLattice) {q q' : Pair n} {y : ℝ × ℝ}
    (h1 : y ∈ (faceTile f q).region W) (h2 : y ∈ (faceTile f q').region W) : q = q' := by
  have hy := tile_sub hw f (n) _ _ q.1.isLt q.2.isLt h1
  obtain ⟨i, -, j, -, -, h⟩ := tile_partition hw f (n) y hy
  have a := h _ _ h1
  have b := h _ _ h2
  exact Prod.ext (Fin.ext (a.1.trans b.1.symm)) (Fin.ext (a.2.trans b.2.symm))

theorem seam_at (hw : W.OnLattice) (q : Pair n) (h : x ∈ (faceTile .tlo q).sites W) :
    seamWord Pal P n W N p x = tw Pal P W N p (faceTile .tlo q) x := by
  have hh : ∃ q : Pair n, x ∈ (faceTile .tlo q).sites W := ⟨q, h⟩
  have he : Classical.choose hh = q :=
    dot_uniq hw (mem_filter.1 (Classical.choose_spec hh)).2 (mem_filter.1 h).2
  rw [seamWord, dif_pos hh, he]

theorem dot_cases {T : Tile} (h : T ∈ tilesAt (n)) (he : T.f = f) :
    ∃ i j : Idx n, T = dotTile f i j := by
  obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 h
  rcases T with ⟨g,j,i,k⟩
  exact ⟨⟨_,h2⟩, ⟨_,h3⟩, by simp only at h1 he; subst j; subst g; rfl⟩

namespace Law
variable (H : Law Pal P c Q V k F A)
local notation "Wo" => (cell Q V k u)
include H
theorem size_tem (hu : u ∈ skin (2^k)) (hf : f.temporal = true) (i j : Idx (dep P V k)) :
    (256 : ℝ) ≤ ((dotTile f i j).sites Wo).card ∧
    ∃ z : Site, ∃ l1 l2 : ℕ, 16 ≤ l1 ∧ 16 ≤ l2 ∧
      (dotTile f i j).sites Wo = Ico z.1 (z.1 + l1) ×ˢ Ico z.2 (z.2 + l2) := by
  have hh := H.gap1 hu i
  have hv := H.gap2 hu j
  let z : Site := (xp Wo (dep P V k) i, yp Wo (dep P V k) j)
  let l1 := (xp Wo (dep P V k) (i+1) - z.1).toNat
  let l2 := (yp Wo (dep P V k) (j+1) - z.2).toNat
  have h1 : 16 ≤ l1 := by dsimp only [l1, z]; omega
  have h2 : 16 ≤ l2 := by dsimp only [l2, z]; omega
  have e : (dotTile f i j).sites Wo = Ico z.1 (z.1 + l1) ×ˢ Ico z.2 (z.2 + l2) := by
    rw [tile_box (H.nq hu).lat hf i.isLt j.isLt]
    congr 2 <;> simp only [dotTile, z, l1, l2] <;> omega
  refine ⟨?_, z, l1, l2, h1, h2, e⟩
  rw [e, card_product]
  simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  exact_mod_cast Nat.mul_le_mul h1 h2

theorem good_tw (hf : f.temporal = true) (hf' : Loose k u f) (i j : Idx (dep P V k)) (p : ZMod 2) :
    let T := dotTile f i j
    let N := F (axis f) (plane u f)
    count (T.sites Wo) (tw Pal P Wo N p T) = target P Wo N T ∧
      parity (T.sites Wo) (tw Pal P Wo N p T) = paint p T := by
  obtain ⟨hc, z, l1, l2, h1, h2, e⟩ := H.size_tem (loose_mem hf') hf i j
  let T := dotTile f i j
  let N := F (axis f) (plane u f)
  have eh := H.elem hf' i j
  rw [hf, if_pos rfl] at eh
  have near : |(target P Wo N T : ℝ) - (T.sites Wo).card| ≤ (T.sites Wo).card / 2 := by
    have hn := abs_le.1 H.d1.nu
    have h3 := mul_le_mul_of_nonneg_right hn.1 (Nat.cast_nonneg (α := ℝ) (T.sites Wo).card)
    have h4 := mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg (α := ℝ) (T.sites Wo).card)
    rw [abs_le] at eh ⊢
    dsimp only [N, T] at h3 h4 ⊢
    constructor <;> linarith
  have he := Pal.tw_ok z l1 l2 (target P Wo N T) (paint p T) h1 h2
  dsimp only at he
  rw [← e] at he
  exact ⟨(he near).1, (he near).2.1⟩

theorem leaf_tem (hf : f.temporal = true) (hf' : Loose k u f) (i j : Idx (dep P V k)) (p : ZMod 2)
    (he : ∀ x ∈ (dotTile f i j).sites Wo, (if f = .tlo then l.wlo else l.whi) x =
      tw Pal P Wo (F (axis f) (plane u f)) p (dotTile f i j) x) :
    Leaf Pal P Wo l (F (axis f) (plane u f)) p (dotTile f i j) := by
  obtain ⟨hn, hp⟩ := H.good_tw hf hf' i j p
  let T := dotTile f i j
  let N := F (axis f) (plane u f)
  let w := if f = .tlo then l.wlo else l.whi
  have h1 : count (T.sites Wo) w = target P Wo N T :=
    (sum_congr rfl (fun x hx => congrArg Letter.n (he x hx))).trans hn
  have h2 : parity (T.sites Wo) w = paint p T :=
    (sum_congr rfl (fun x hx => congrArg Letter.par (he x hx))).trans hp
  refine ⟨fun h => (Bool.false_ne_true (h.symm.trans hf)).elim, fun _ => ?_, ?_, ?_⟩
  · change StdTemporal Pal Wo w T
    refine ⟨paint p T, fun x hx => ?_⟩
    rw [NP, h1]; exact he x hx
  · rw [valAt, if_pos (show (dotTile f i j).f.temporal = true from hf)]; exact h1
  · rw [valAt, if_pos (show (dotTile f i j).f.temporal = true from hf)]; exact h2
end Law
end Wall
end FH.C8
#print axioms FH.C8.Wall.Law.leaf_tem
