/-
  Free temporal seams. Construct one deterministic word on an m-face,
  from the palette on its elementary spatial rectangles. A seam uses
  the same word on both sides.
-/
import FH.SH_BLaws
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin FH.HX.Cu Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {A : ℝ} {u : N3} {f : Face} {d : Frame Q m b r}
    {p : ZMod 2} {N : ℤ} {l : Record} {x : Site}

abbrev Pair (P : Params) (m : ℕ) := Idx P m × Idx P m
def faceTile (f : Face) (q : Pair P m) : Tile := dotTile f q.1 q.2
def tw (Pal : Palette) (P : Params) (W : Box) (N : ℤ) (p : ZMod 2) (T : Tile) :=
  Pal.tw (T.sites W) (target P W N T) (paint p T)

def seamWord (Pal : Palette) (P : Params) (m : ℕ) (W : Box) (N : ℤ) (p : ZMod 2) : Word :=
  fun x => if h : ∃ q : Pair P m, x ∈ (faceTile .tlo q).sites W then
    tw Pal P W N p (faceTile .tlo (Classical.choose h)) x else .e

theorem dot_uniq (hw : W.OnLattice) {q q' : Pair P m} {y : ℝ × ℝ}
    (h1 : y ∈ (faceTile f q).region W) (h2 : y ∈ (faceTile f q').region W) : q = q' := by
  have hy := tile_sub hw f (dep P m) _ _ q.1.isLt q.2.isLt h1
  obtain ⟨i, -, j, -, -, h⟩ := tile_partition hw f (dep P m) y hy
  have a := h _ _ h1
  have b := h _ _ h2
  exact Prod.ext (Fin.ext (a.1.trans b.1.symm)) (Fin.ext (a.2.trans b.2.symm))

theorem seam_at (hw : W.OnLattice) (q : Pair P m) (h : x ∈ (faceTile .tlo q).sites W) :
    seamWord Pal P m W N p x = tw Pal P W N p (faceTile .tlo q) x := by
  have hh : ∃ q : Pair P m, x ∈ (faceTile .tlo q).sites W := ⟨q, h⟩
  have he : Classical.choose hh = q :=
    dot_uniq hw (mem_filter.1 (Classical.choose_spec hh)).2 (mem_filter.1 h).2
  rw [seamWord, dif_pos hh, he]

theorem dot_cases {T : Tile} (h : T ∈ tilesAt (dep P m)) (he : T.f = f) :
    ∃ i j : Idx P m, T = dotTile f i j := by
  obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 h
  rcases T with ⟨g,j,i,k⟩
  exact ⟨⟨_,h2⟩, ⟨_,h3⟩, by simp only at h1 he; subst j; subst g; rfl⟩

namespace Law
variable (H : Law d Pal P F A)
local notation "V" => (cell Q m d.hm r.y u)
include H

theorem size_tem (hf : f.temporal = true) (i j : Idx P m) :
    (256 : ℝ) ≤ ((dotTile f i j).sites V).card ∧
    ∃ z : Site, ∃ l1 l2 : ℕ, 16 ≤ l1 ∧ 16 ≤ l2 ∧
      (dotTile f i j).sites V = Ico z.1 (z.1 + l1) ×ˢ Ico z.2 (z.2 + l2) := by
  have hh := H.gap1 u i
  have hv := H.gap2 u j
  let z : Site := (xp V (dep P m) i, yp V (dep P m) j)
  let l1 := (xp V (dep P m) (i+1) - z.1).toNat
  let l2 := (yp V (dep P m) (j+1) - z.2).toNat
  have h1 : 16 ≤ l1 := by dsimp only [l1, z]; omega
  have h2 : 16 ≤ l2 := by dsimp only [l2, z]; omega
  have e : (dotTile f i j).sites V = Ico z.1 (z.1 + l1) ×ˢ Ico z.2 (z.2 + l2) := by
    rw [tile_box (d.lattice u) hf i.isLt j.isLt]
    congr 2 <;> simp only [dotTile, z, l1, l2] <;> omega
  refine ⟨?_, z, l1, l2, h1, h2, e⟩
  rw [e, card_product]
  simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  exact_mod_cast Nat.mul_le_mul h1 h2

theorem good_tw (hf : f.temporal = true) (hf' : Free b u f) (i j : Idx P m) (p : ZMod 2) :
    let T := dotTile f i j
    let N := F (axis f) (plane u f)
    count (T.sites V) (tw Pal P V N p T) = target P V N T ∧
      parity (T.sites V) (tw Pal P V N p T) = paint p T := by
  obtain ⟨hc, z, l1, l2, h1, h2, e⟩ := H.size_tem (u := u) hf i j
  let T := dotTile f i j
  let N := F (axis f) (plane u f)
  have eh := H.elem hf' i j
  rw [hf, if_pos rfl] at eh
  have near : |(target P V N T : ℝ) - (T.sites V).card| ≤ (T.sites V).card / 2 := by
    have hn := abs_le.1 H.nu
    have h3 := mul_le_mul_of_nonneg_right hn.1 (Nat.cast_nonneg (α := ℝ) (T.sites V).card)
    have h4 := mul_le_mul_of_nonneg_right hn.2 (Nat.cast_nonneg (α := ℝ) (T.sites V).card)
    rw [abs_le] at eh ⊢
    dsimp only [N, T] at h3 h4 ⊢
    constructor <;> linarith
  have he := Pal.tw_ok z l1 l2 (target P V N T) (paint p T) h1 h2
  dsimp only at he
  rw [← e] at he
  exact ⟨(he near).1, (he near).2.1⟩

theorem leaf_tem (hf : f.temporal = true) (hf' : Free b u f) (i j : Idx P m) (p : ZMod 2)
    (he : ∀ x ∈ (dotTile f i j).sites V, (if f = .tlo then l.wlo else l.whi) x =
      tw Pal P V (F (axis f) (plane u f)) p (dotTile f i j) x) :
    Leaf Pal P V l (F (axis f) (plane u f)) p (dotTile f i j) := by
  obtain ⟨hn, hp⟩ := H.good_tw hf hf' i j p
  let T := dotTile f i j
  let N := F (axis f) (plane u f)
  let w := if f = .tlo then l.wlo else l.whi
  have h1 : count (T.sites V) w = target P V N T :=
    (sum_congr rfl (fun x hx => congrArg Letter.n (he x hx))).trans hn
  have h2 : parity (T.sites V) w = paint p T :=
    (sum_congr rfl (fun x hx => congrArg Letter.par (he x hx))).trans hp
  refine ⟨fun h => (Bool.false_ne_true (h.symm.trans hf)).elim, fun _ => ?_, ?_, ?_⟩
  · change StdTemporal Pal V w T
    refine ⟨paint p T, fun x hx => ?_⟩
    rw [NP, h1]; exact he x hx
  · rw [valAt, if_pos (show (dotTile f i j).f.temporal = true from hf)]; exact h1
  · rw [valAt, if_pos (show (dotTile f i j).f.temporal = true from hf)]; exact h2
end Law

#print axioms seam_at
#print axioms Law.leaf_tem
end FH.QG.SH.B
