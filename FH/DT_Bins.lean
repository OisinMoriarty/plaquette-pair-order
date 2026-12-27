/-
Counting the spatial and time bins meeting one face tile, with arbitrary lattice offset and time phase.
-/
import FH.DT_Crowd
import FH.Fin_Tiles
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
def firstAxis : Face → Bool
  | .x1lo | .x1hi => true
  | _ => false
def normal (f : Face) (p : Site) : ℤ := if firstAxis f then p.1 else p.2
def along (f : Face) (p : Site) : ℤ := if firstAxis f then p.2 else p.1
def xp (m : ℕ) (o : ℤ) (j k : ℕ) : ℤ := xplane o false o (o + m) j k
def spanX (m : ℕ) (o : ℤ) (j k : ℕ) := Finset.Ico (xp m o j k) (xp m o j (k+1))
def spanT (Q : Box) (j k : ℕ) := Finset.Icc ⌊tplane Q j k⌋ ⌊tplane Q j (k+1)⌋
def bins (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (U : Tile) :=
  spanX m (along U.f y.1) U.j U.k1 ×ˢ spanT (cutBox m hm y) U.j U.k2
def binOf (m : ℕ) (y : Site × ℝ) (U : Tile) (e : TE) : ℤ × ℤ :=
  (along U.f (lf m y.1 (src e)),⌊liftR m y.2 e.1⌋)

variable {m : ℕ} {hm : 0 < m} {j k : ℕ} {o : ℤ} {y : Site × ℝ} {U : Tile}

theorem spanX_le (hd : b₀ ∣ m) (hr : 1024 ≤ rj m j) (hk : k < 2 ^ j) :
    ((spanX m o j k).card : ℝ) ≤ (5/4)*rj m j := by
  have w := FH.Fin.tile_width o false o m (by simp) hd m 0 (by simp) j k hk
  rw [zero_div,add_zero,abs_lt] at w
  change -256 < ((xp m o j (k+1)-xp m o j k : ℤ) : ℝ) - rj m j ∧
    ((xp m o j (k+1)-xp m o j k : ℤ) : ℝ) - rj m j < 256 at w
  have hp : 0 ≤ xp m o j (k+1)-xp m o j k := by
    exact_mod_cast (show (0:ℝ) ≤ ((xp m o j (k+1)-xp m o j k : ℤ) : ℝ) by linarith)
  unfold spanX
  rw [Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  linarith

theorem spanT_le (hr : 1024 ≤ rj m j) (k : ℕ) :
    ((spanT (cutBox m hm y) j k).card : ℝ) ≤ (5/4) * rj m j := by
  set Q := cutBox m hm y
  have e : tplane Q j (k+1) - tplane Q j k = rj m j := by
    unfold tplane rj Q cutBox
    dsimp only
    push_cast; ring
  have le : ⌊tplane Q j k⌋ ≤ ⌊tplane Q j (k+1)⌋ := Int.floor_mono (by linarith)
  unfold spanT
  rw [Int.card_Icc]
  have nc : 0 ≤ ⌊tplane Q j (k+1)⌋ + 1 - ⌊tplane Q j k⌋ := by omega
  rw [← Int.cast_natCast,Int.toNat_of_nonneg nc]
  push_cast
  linarith [Int.floor_le (tplane Q j (k+1)),Int.lt_floor_add_one (tplane Q j k)]

theorem bins_le (hd : b₀ ∣ m) (hr : 1024 ≤ U.width (cutBox m hm y)) (hk : U.k1 < 2^U.j) :
    ((bins m hm y U).card : ℝ) ≤ 2 * U.width (cutBox m hm y)^2 := by
  unfold bins
  rw [Finset.card_product,Nat.cast_mul]
  change 1024 ≤ rj m U.j at hr
  refine le_trans (mul_le_mul (spanX_le hd hr hk) (spanT_le hr _) (by positivity)
    (by linarith)) ?_
  change _ ≤ 2 * (rj m U.j)^2
  nlinarith [sq_nonneg (rj m U.j)]


theorem floor_mod (m : ℕ) (t x : ℝ) : ⌊liftR m t x⌋ % (m:ℤ) = ⌊x⌋ % m := by
  rw [liftR,show (m:ℝ)*↑⌊(x-t)/m⌋ = ((m*⌊(x-t)/m⌋:ℤ):ℝ) by push_cast; rfl,
    Int.floor_sub_intCast,Int.sub_mul_emod_self_left]

theorem floor_orig (hm : 0 < m) {s t v : ℝ}
    (hs : 0 < s ∧ s < m) (ht : 0 < t ∧ t < m) (e : ⌊liftR m v s⌋ = ⌊liftR m v t⌋) :
    ⌊s⌋₊ = ⌊t⌋₊ := by
  have s0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.2 hs.1.le
  have t0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 ht.1.le
  have s1 : ⌊s⌋ < (m:ℤ) := by exact_mod_cast (Int.floor_le s).trans_lt hs.2
  have t1 : ⌊t⌋ < (m:ℤ) := by exact_mod_cast (Int.floor_le t).trans_lt ht.2
  have z := congrArg (fun k : ℤ => k % m) e
  dsimp only at z
  rw [floor_mod,floor_mod] at z
  rw [← Int.floor_toNat,← Int.floor_toNat,uniqZ hm (o := 0) ⟨s0,by omega⟩ ⟨t0,by omega⟩ z]

theorem xp_mono (hd : b₀ ∣ m) (o : ℤ) (j : ℕ) : Monotone (xp m o j) := by
  obtain ⟨r,hr⟩ := hd
  have e : ∀ k, xp m o j k = o + 256 * FH.Fin.gplane false 0 r j k := by
    intro k
    have z := FH.Fin.xplane_eq o false 0 r j k
    rw [mul_zero,add_zero] at z
    unfold xp
    rw [hr]; push_cast
    exact z
  refine monotone_nat_of_le_succ fun k => ?_
  rw [e,e]
  have h := FH.Fin.gplane_step (up := false) (show (0:ℤ) ≤ r by omega) j k
  omega

theorem xidx (hd : b₀ ∣ m) {i : ℕ} {x : ℤ} (h : x ∈ spanX m o j i) (k' : x ∈ spanX m o j k) :
    i = k := by
  obtain ⟨a,b⟩ := Finset.mem_Ico.1 h
  obtain ⟨c,d⟩ := Finset.mem_Ico.1 k'
  rcases lt_trichotomy i k with u|u|u
  · exact False.elim (not_lt_of_ge ((xp_mono hd o j (Nat.succ_le_of_lt u)).trans c) b)
  · exact u
  · exact False.elim (not_lt_of_ge ((xp_mono hd o j (Nat.succ_le_of_lt u)).trans a) d)

theorem tidx {Q : Box} {i : ℕ} {x : ℝ} (h : x ∈ ivlt Q j i) (k' : x ∈ ivlt Q j k) :
    i = k := by
  have a : Monotone (tplane Q j) := by
    intro u v e
    unfold tplane
    have q := Q.hlen
    gcongr
  rcases lt_trichotomy i k with u|u|u
  · exact False.elim (not_lt_of_ge ((a (Nat.succ_le_of_lt u)).trans k'.1) h.2)
  · exact u
  · exact False.elim (not_lt_of_ge ((a (Nat.succ_le_of_lt u)).trans h.1) k'.2)

end FH.DT
#print axioms FH.DT.bins_le
#print axioms FH.DT.floor_orig

