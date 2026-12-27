/-
  Ordinary m-faces. A mixed difference of rounded prefix counts gives
  the prescribed integer on the root and error at most two on every
  tile. On time faces the density is integrated against actual site
  counts. The uncentred remainder is distributed by dyadic area.
-/
import FH.SH_BRimPort
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin Finset Classical
variable {W : Box} {P : Params} {T : Tile} {j i l : ℕ}

def xp (W : Box) := xplane W.ph.o.1 W.ph.up1 W.x1 (W.x1 + W.L1)
def yp (W : Box) := xplane W.ph.o.2 W.ph.up2 W.x2 (W.x2 + W.L2)

theorem px_mono (hw : W.OnLattice) (j i : ℕ) : xp W j i ≤ xp W j (i+1) :=
  Int.cast_le (R := ℝ) |>.mp ((halving1 hw .tlo).mono j i)
theorem py_mono (hw : W.OnLattice) (j i : ℕ) : yp W j i ≤ yp W j (i+1) :=
  Int.cast_le (R := ℝ) |>.mp ((halving2 hw .tlo).mono j i)

theorem tile_box (hw : W.OnLattice) (hf : T.f.temporal = true)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    T.sites W = Ico (xp W T.j T.k1) (xp W T.j (T.k1+1)) ×ˢ
      Ico (yp W T.j T.k2) (yp W T.j (T.k2+1)) := by
  ext x
  have he : ((x.1 : ℝ), (x.2 : ℝ)) ∈ T.region W ↔
      x ∈ Ico (xp W T.j T.k1) (xp W T.j (T.k1+1)) ×ˢ
        Ico (yp W T.j T.k2) (yp W T.j (T.k2+1)) := by
    rcases T with ⟨f, j, i, l⟩
    cases f <;> simp [Face.temporal] at hf
      <;> simp only [Tile.region, ivl1, ivl2, xp, yp, Set.mem_prod, Set.mem_Ico,
        Int.cast_le, Int.cast_lt, mem_product, mem_Ico]
  rw [Tile.sites, mem_filter, ← he]
  exact and_iff_right_of_imp fun h => temp_in hf (tile_sub hw T.f T.j T.k1 T.k2 h1 h2 h)

theorem tile_card (hw : W.OnLattice) (hf : T.f.temporal = true)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    ((T.sites W).card : ℝ) = ((xp W T.j (T.k1+1) : ℝ) - xp W T.j T.k1) *
      ((yp W T.j (T.k2+1) : ℝ) - yp W T.j T.k2) := by
  have cast (a b : ℤ) (h : a ≤ b) : ((b-a).toNat : ℝ) = (b : ℝ) - a := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h), Int.cast_sub]
  rw [tile_box hw hf h1 h2, card_product, Int.card_Ico, Int.card_Ico, Nat.cast_mul,
    cast _ _ (px_mono hw _ _), cast _ _ (py_mono hw _ _)]

def excess (P : Params) (W : Box) (temp : Bool) (N : ℤ) :=
  (N : ℝ) - if temp then P.ν * W.s^2 else 0
def mean (P : Params) (W : Box) (temp : Bool) (N : ℤ) := excess P W temp N / W.s^2
def oriented (f : Face) (x : ℝ) := if pos f then x else -x
def anchor (P : Params) (W : Box) (f : Face) (N : ℤ) := oriented f (mean P W f.temporal N)
def pref (P : Params) (W : Box) (temp : Bool) (N : ℤ) (j i l : ℕ) :=
  excess P W temp N * i * l / ((2:ℝ)^j)^2 +
    if temp then P.ν * ((xp W j i : ℝ) - W.x1) * ((yp W j l : ℝ) - W.x2) else 0
def target (P : Params) (W : Box) (N : ℤ) (T : Tile) :=
  rd (pref P W T.f.temporal N T.j) T.k1 T.k2
def paint (p : ZMod 2) (T : Tile) := if T.k1 = 0 ∧ T.k2 = 0 then p else 0

theorem pref_even (P : Params) (W : Box) (temp : Bool) (N : ℤ) (j i l : ℕ) :
    pref P W temp N (j+1) (2*i) (2*l) = pref P W temp N j i l := by
  simp only [pref, xp, yp, xplane_even_D, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  congr 1
  ring

theorem pref_root (P : Params) (temp : Bool) (N : ℤ)
    (h1 : (W.L1 : ℝ) = W.s) (h2 : (W.L2 : ℝ) = W.s) :
    pref P W temp N 0 1 1 = N := by
  cases temp <;> simp [pref, excess, xp, yp, xplane, h1, h2]
  ring

theorem target_root (P : Params) (N : ℤ) (f : Face)
    (h1 : (W.L1 : ℝ) = W.s) (h2 : (W.L2 : ℝ) = W.s) :
    target P W N ⟨f,0,0,0⟩ = N := by
  simp only [target, rd, mx, zero_add, pref_root P _ N h1 h2, round_intCast]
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

def child (T : Tile) (c : Fin 4) : Tile :=
  ⟨T.f, T.j+1, (kid (T.k1,T.k2) c).1, (kid (T.k1,T.k2) c).2⟩

theorem child_bounds (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) (c : Fin 4) :
    (child T c).k1 < 2^(child T c).j ∧ (child T c).k2 < 2^(child T c).j := by
  simp only [child, kid, pow_succ]; omega

theorem target_children (P : Params) (W : Box) (N : ℤ) (T : Tile) :
    target P W N T = ∑ c, target P W N (child T c) := by
  have he (i : ℕ) : 2*i + 1 + 1 = 2*(i+1) := by omega
  simp [target, child, kid, Fin.sum_univ_four, rd, mx, he, pref_even]
  abel
theorem paint_children (p : ZMod 2) (T : Tile) :
    paint p T = ∑ c, paint p (child T c) := by
  simp [paint, child, kid, Fin.sum_univ_four]

#print axioms target_error
#print axioms target_children
end FH.QG.SH.B
