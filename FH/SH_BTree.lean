/-
  Operation B. The dyadic tree on an inherited m-face is the exact
  subtree of the enclosing box. The two rounding origins need only
  be congruent modulo b₀. The rounding directions agree by CutConv.
-/
import FH.SH_BReduce
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin Finset
variable {Q : Box} {m b k : ℕ} {r : CellRec} {P : Params} {u : N3} {f : Face}
    {T : Tile} {j : ℕ}

theorem round_same {o o' : ℤ} (h : (b₀ : ℤ) ∣ o' - o) (q : ℚ) :
    roundTo o' false q = roundTo o false q := by
  obtain ⟨x, hx⟩ := h
  have e : o' = o + b₀ * x := by omega
  have e' : (q - o') / b₀ = (q - o) / b₀ - x := by
    rw [e]; norm_num [b₀]; ring
  simp only [roundTo, Bool.false_eq_true, if_false, e', Int.floor_sub_intCast]
  rw [e]; ring

theorem xp_same {o o' : ℤ} (h : (b₀ : ℤ) ∣ o' - o) (lo hi : ℤ) (j i : ℕ) :
    xplane o' false lo hi j i = xplane o false lo hi j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp only [xplane, ih, round_same h]

def a1 : Face → Fin 3
  | .x1lo | .x1hi => 1
  | _ => 0
def a2 : Face → Fin 3
  | .tlo | .thi => 1
  | _ => 2

def root (k : ℕ) (u : N3) (f : Face) : Tile := ⟨f, k, u (a1 f), u (a2 f)⟩
def embed (k : ℕ) (u : N3) (T : Tile) : Tile :=
  ⟨T.f, k + T.j, 2^T.j * u (a1 T.f) + T.k1, 2^T.j * u (a2 T.f) + T.k2⟩

theorem emb0 (k : ℕ) (u : N3) (f : Face) : embed k u ⟨f,0,0,0⟩ = root k u f := by
  simp [embed, root]
theorem root_mem (hu : ∀ i, u i < 2 ^ k) (f : Face) : root k u f ∈ tilesAt k :=
  mem_tilesAt_D.2 ⟨rfl, hu _, hu _⟩
theorem emb_mem_at (hu : ∀ i, u i < 2 ^ k) (ht : T ∈ tilesAt j) : embed k u T ∈ tilesAt (k+j) := by
  obtain ⟨e, h1, h2⟩ := mem_tilesAt_D.1 ht
  have hi {a i : ℕ} (ha : a < 2 ^ k) (hi : i < 2 ^ j) : 2 ^ j * a + i < 2 ^ (k+j) := by
    have he := Nat.mul_le_mul_left (2^j) ha
    rw [Nat.mul_succ] at he
    rw [add_comm k j, pow_add]
    omega
  rw [mem_tilesAt_D]
  simp only [embed, e]
  exact ⟨trivial, hi (hu _) h1, hi (hu _) h2⟩

namespace Frame
variable (d : Frame Q m b r) (o : Outer P Q k m) (hu : ∀ i, u i < 2^k)
local notation "W" => (cell Q m d.hm r.y u)
theorem lattice (u : N3) : (cell Q m d.hm r.y u).OnLattice := (cell_cube d.hm u d.x0 d.y0 d.dv).1

include d o hu
theorem xp1_eq (j i : ℕ) (hi : i ≤ 2^j) :
    xplane (W).ph.o.1 (W).ph.up1 (W).x1 ((W).x1 + (W).L1) j i =
      xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (k + j) (2^j * u 0 + i) := by
  have h0 : (b₀ : ℤ) ∣ r.y.1.1 - Q.ph.o.1 := by
    rw [show r.y.1.1 - Q.ph.o.1 = (Q.x1 - Q.ph.o.1) - (Q.x1 - r.y.1.1) by ring]
    exact dvd_sub o.lat.1 d.x0
  rw [← xplane_restrict _ _ _ _ _ _ _ _ hi, o.x1 (hu 0).le, o.x1 (hu 0), o.cv.1]
  simp [cell, coarse, xp_same h0, add_mul, add_assoc]

theorem xp2_eq (j i : ℕ) (hi : i ≤ 2^j) :
    xplane (W).ph.o.2 (W).ph.up2 (W).x2 ((W).x2 + (W).L2) j i =
      xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (k + j) (2^j * u 1 + i) := by
  have h0 : (b₀ : ℤ) ∣ r.y.1.2 - Q.ph.o.2 := by
    rw [show r.y.1.2 - Q.ph.o.2 = (Q.x2 - Q.ph.o.2) - (Q.x2 - r.y.1.2) by ring]
    exact dvd_sub o.lat.2.1 d.y0
  rw [← xplane_restrict _ _ _ _ _ _ _ _ hi, o.x2 (hu 1).le, o.x2 (hu 1), o.cv.2]
  simp [cell, coarse, xp_same h0, add_mul, add_assoc]

omit hu in
theorem tp_eq (u : N3) (j i : ℕ) :
    tplane (cell Q m d.hm r.y u) j i = tplane Q (k + j) (2^j * u 2 + i) := by
  rw [tplane, tplane, o.t]
  simp only [cell, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp; ring

theorem pl1_eq (f : Face) (j i : ℕ) (hi : i ≤ 2^j) :
    pl1 W f j i = pl1 Q f (k+j) (2^j * u (a1 f) + i) := by
  cases f <;> first | exact congrArg (Int.cast : ℤ → ℝ) (d.xp1_eq o hu j i hi)
                    | exact congrArg (Int.cast : ℤ → ℝ) (d.xp2_eq o hu j i hi)
theorem pl2_eq (f : Face) (j i : ℕ) (hi : i ≤ 2^j) :
    pl2 W f j i = pl2 Q f (k+j) (2^j * u (a2 f) + i) := by
  cases f <;> first | exact d.tp_eq o u j i | exact congrArg (Int.cast : ℤ → ℝ) (d.xp2_eq o hu j i hi)

theorem region_eq (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    (embed k u T).region Q = T.region W := by
  rcases T with ⟨f, j, i, l⟩
  dsimp only at h1 h2
  simp only [embed, Fin.region_eq, d.pl1_eq o hu _ _ _ h1.le, d.pl1_eq o hu _ _ _ h1,
    d.pl2_eq o hu _ _ _ h2.le, d.pl2_eq o hu _ _ _ h2, add_assoc]

theorem sub (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    (embed k u T).region Q ⊆ (root k u T.f).region Q := by
  rw [d.region_eq o hu h1 h2, ← emb0, d.region_eq o hu (by simp) (by simp)]
  exact tile_sub (d.lattice u) T.f T.j T.k1 T.k2 h1 h2

theorem emb_all (ht : T ∈ allTiles P.B W) : embed k u T ∈ allTiles P.B Q := by
  obtain ⟨h1, h2⟩ := mem_allTiles ht
  refine mem_biUnion.2 ⟨k + T.j, mem_range.2 ?_, emb_mem_at hu h2⟩
  rw [o.last]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left h1 _)

omit hu in
theorem width_eq (u : N3) (T : Tile) :
    (embed k u T).width Q = T.width (cell Q m d.hm r.y u) := by
  rw [Tile.width, Tile.width, o.s]
  simp only [embed, cell, pow_add]; field_simp

end Frame
#print axioms Frame.region_eq
#print axioms Frame.sub
end FH.QG.SH.B
