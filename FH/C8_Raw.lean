/-
Inherited walls are exact subtrees. Both the lower and upper words on a temporal face use the sites of that face only.
-/
import FH.C8_Emb
import FH.SH_BInherited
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


theorem sites_iff {x : Site} (hV : V.OnLattice) (hT : T ∈ tilesAt T.j)
    (hf : T.f.temporal = true) :
    x ∈ T.sites V ↔ ((x.1:ℝ),(x.2:ℝ)) ∈ T.region V := by
  rw [Tile.sites,mem_filter]
  obtain ⟨-,h1,h2⟩ := mem_tilesAt_D.mp hT
  exact and_iff_right_of_imp fun h => QG.SH.B.temp_in hf (tile_sub hV T.f T.j T.k1 T.k2 h1 h2 h)

theorem embed_inj (k : ℕ) (u : N3) : Function.Injective (embed k u) := by
  rintro ⟨f,j,i,l⟩ ⟨f',j',i',l'⟩
  simp only [embed,Tile.mk.injEq,add_right_inj]
  rintro ⟨rfl,rfl,h1,h2⟩
  rw [add_right_inj] at h1 h2
  rw [h1,h2];simp

theorem all_at {B : ℕ} (ht : T ∈ tilesAt j) (h : j ≤ lastLevel B W.s) :
    T ∈ allTiles B W := mem_biUnion.2 ⟨_,mem_range.2 (Nat.lt_succ_of_le h),ht⟩

theorem same_region {U : Tile} (ht : T.f = U.f) (hr : T.region W = U.region V) (w : Record) :
    onTile W w T = onTile V w U := by simp only [onTile,ht,hr]

namespace Mid
variable (hu : Mid k u) (g : Mesh P c Q V k)
local notation "C" => (sub V k u)
include hu g
theorem reg (ht : T ∈ tilesAt T.j) : (embed k u T).region V = T.region C := by
  obtain ⟨-,h1,h2⟩ := mem_tilesAt_D.mp ht
  exact hu.region_eq g h1 h2

theorem sites (ht : T ∈ tilesAt T.j) (hf : T.f.temporal = true) :
    (embed k u T).sites V = T.sites C := by
  ext x
  rw [sites_iff (T:=embed k u T) g.cube.1 (emb_mem_at hu.lt ht) hf,
    sites_iff (hu.lat g) ht hf,hu.reg g ht]

theorem on (ht : T ∈ tilesAt T.j) (w : Record) :
    onTile V w (embed k u T) = onTile C w T := by
  refine same_region ?_ (hu.reg g ht) w
  rfl

theorem feet (he : FeetOn C w) : FeetOn V w := by
  intro b hb
  have e := hu.reg g (T:=⟨b.f,0,0,0⟩) (mem_tilesAt_D.mpr (by simp))
  have m := root_mem (k:=k) hu.lt b.f
  rw [QG.SH.B.emb0] at e
  have hr := he b hb
  rw [← e] at hr
  exact tile_sub g.cube.1 b.f k _ _ (mem_tilesAt_D.mp m).2.1 (mem_tilesAt_D.mp m).2.2 hr

theorem rawFrom (w : Record) (f : Face) :
    RawFrom P.B V (raw w f) C w {f} := by
  intro T ht hf
  have hm := (mem_allTiles ht).2
  refine ⟨embed k u T,hu.emb_all g ht,rfl,hu.reg g hm,width_eq ..,?_,hu.sites g hm,
    fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  rw [hu.on g hm,raw_tile,if_pos (mem_singleton.mp hf)]

end Mid
end FH.C8
#print axioms FH.C8.Mid.rawFrom
