/-
On interior cells the full dyadic subtree agrees with the corresponding virtual-grid subtree, down to the last level. The rounding flags may be arbitrary.
-/
import FH.C8_Mid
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

namespace Mid
variable (hu : Mid k u) (g : Mesh P c Q V k)
local notation "W" => (sub V k u)

theorem tp_eq (V : Box) (k : ℕ) (u : N3) (j i : ℕ) :
    tplane (sub V k u) j i = tplane V (k+j) (2^j * u 2 + i) := by
  rw [tplane, tplane]
  simp only [sub,subBox,tplane,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp;ring

theorem width_eq (V : Box) (k : ℕ) (u : N3) (T : Tile) :
    (embed k u T).width V = T.width (sub V k u) := by
  simp only [Tile.width,embed,sub,subBox,pow_add];field_simp

include hu g

theorem xp1_eq (j i : ℕ) (hi : i ≤ 2^j) :
    xplane (W).ph.o.1 (W).ph.up1 (W).x1 ((W).x1 + (W).L1) j i =
      xplane V.ph.o.1 V.ph.up1 V.x1 (V.x1 + V.L1) (k + j) (2^j * u 0 + i) := by
  rw [← xplane_restrict _ _ _ _ _ _ _ _ hi,(hu.ends g.toFit).1];rfl

theorem xp2_eq (j i : ℕ) (hi : i ≤ 2^j) :
    xplane (W).ph.o.2 (W).ph.up2 (W).x2 ((W).x2 + (W).L2) j i =
      xplane V.ph.o.2 V.ph.up2 V.x2 (V.x2 + V.L2) (k + j) (2^j * u 1 + i) := by
  rw [← xplane_restrict _ _ _ _ _ _ _ _ hi,(hu.ends g.toFit).2.1];rfl

theorem pl1_eq (f : Face) (j i : ℕ) (hi : i ≤ 2^j) :
    pl1 W f j i = pl1 V f (k+j) (2^j * u (a1 f) + i) := by
  cases f <;> first | exact congrArg (Int.cast : ℤ → ℝ) (hu.xp1_eq g j i hi)
                    | exact congrArg (Int.cast : ℤ → ℝ) (hu.xp2_eq g j i hi)
theorem pl2_eq (f : Face) (j i : ℕ) (hi : i ≤ 2^j) :
    pl2 W f j i = pl2 V f (k+j) (2^j * u (a2 f) + i) := by
  cases f <;> first | exact tp_eq V k u j i | exact congrArg (Int.cast : ℤ → ℝ) (hu.xp2_eq g j i hi)

theorem region_eq (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    (embed k u T).region V = T.region W := by
  rcases T with ⟨f, j, i, l⟩
  dsimp only at h1 h2
  simp only [embed, Fin.region_eq, hu.pl1_eq g _ _ _ h1.le, hu.pl1_eq g _ _ _ h1,
    hu.pl2_eq g _ _ _ h2.le, hu.pl2_eq g _ _ _ h2, add_assoc]

theorem reg_sub (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    (embed k u T).region V ⊆ (root k u T.f).region V := by
  rw [hu.region_eq g h1 h2, ← QG.SH.B.emb0, hu.region_eq g (by simp) (by simp)]
  exact tile_sub (hu.lat g) T.f T.j T.k1 T.k2 h1 h2

theorem emb_all (ht : T ∈ allTiles P.B W) : embed k u T ∈ allTiles P.B V := by
  obtain ⟨h1, h2⟩ := mem_allTiles ht
  refine mem_biUnion.2 ⟨k + T.j, mem_range.2 ?_, emb_mem_at hu.lt h2⟩
  rw [g.last]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left h1 _)

end Mid
end FH.C8
#print axioms FH.C8.Mid.region_eq
