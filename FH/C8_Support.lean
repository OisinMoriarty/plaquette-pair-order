/-
A parent tile of sufficiently fine level that sees an action of a single patch is always a descendant of that patch.
-/
import FH.C8_Raw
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


theorem tile_eq {U : Tile} {f : Face} {x : ℝ × ℝ} (hV : V.OnLattice)
    (h₀ : x ∈ (⟨f,0,0,0⟩:Tile).region V) (hf : T.f = f) (hg : U.f = f)
    (ht : x ∈ T.region V) (hu : x ∈ U.region V) (h : T.j = U.j) : T = U := by
  rcases T with ⟨F,j,i,l⟩
  rcases U with ⟨g,b,m,n⟩
  dsimp only at hf hg h
  subst g;subst b
  subst F
  obtain ⟨p,-,q,-,_,h'⟩ := tile_partition hV f j x h₀
  obtain ⟨i1,i2⟩ := h' i l ht
  obtain ⟨j1,j2⟩ := h' m n hu
  rw [i1,i2,j1,j2]

namespace Mid
variable (hu : Mid k u) (g : Mesh P c Q V k)
local notation "C" => (sub V k u)
include hu g

theorem support (hw : FeetOn C w) (hT : T ∈ tilesAt (k+j)) (hp : 0 < KP V w T) :
    T ∈ (tilesAt j).image (embed k u) := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hp)
  obtain ⟨hm,h'⟩ := List.mem_filter.mp hb
  obtain ⟨hf,hx⟩ := of_decide_eq_true h'
  obtain ⟨p,hp,q,hq,hb',-⟩ := tile_partition (hu.lat g) b.f j b.foot (hw b hm)
  let U : Tile := ⟨b.f,j,p,q⟩
  have hU : U ∈ tilesAt j := mem_tilesAt_D.mpr ⟨rfl,hp,hq⟩
  refine mem_image.mpr ⟨U,hU,?_⟩
  refine tile_eq g.cube.1 (hu.feet g hw b hm) rfl hf.symm ?_ hx (mem_tilesAt_D.mp hT).1.symm
  rw [hu.reg g (T:=U) hU];exact hb'

theorem support_all (hw : FeetOn C w) (hT : T ∈ allTiles P.B V) (hk : k ≤ T.j)
    (hp : 0 < KP V w T) : T ∈ (allTiles P.B C).image (embed k u) := by
  have ht := mem_allTiles hT
  obtain ⟨U,hU,e⟩ := mem_image.mp (hu.support (j:=T.j-k) g hw (by rw [Nat.add_sub_of_le hk];exact ht.2) hp)
  refine mem_image.mpr ⟨U,all_at hU ?_,e⟩
  have hj := ht.1
  rw [g.last] at hj
  change T.j - k ≤ dep P V k
  omega

theorem inc (hw : FeetOn C w) (hT : T ∈ allTiles P.B V) (hk : 3 * V.s ^ P.ζ ≤ size V k)
    (hs : T.width V ≤ 3 * V.s ^ P.ζ) (hp : 0 < KP V w T) :
    T ∈ (allTiles P.B C).image (embed k u) := by
  refine hu.support_all g hw hT ?_ hp
  by_contra! hh
  have s : 0 < V.s := by linarith [g.toFit.vpos]
  have h : (2:ℝ)^T.j < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hh
  exact (div_lt_div_of_pos_left s (by positivity) h).not_ge (hs.trans hk)

end Mid
end FH.C8
#print axioms FH.C8.Mid.inc
