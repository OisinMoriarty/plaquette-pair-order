/-
At fine levels the sum for one raw wall in the root equals the sum on its own patch. At the coarse levels the crowding test has no terms.
-/
import FH.C8_Support
import FH.C8_Clock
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


def tailFee (P : Params) (s : ℝ) (V : Box) (r : Record) (T : Tile) :=
  T.width V * max 0 (KP V r T - P.C₀ * s ^ (2 * P.σ) * T.width V ^ 2)

theorem tail_zero (hc : 0 ≤ P.C₀) (hs : 0 ≤ a) (hz : KP V r T = 0) :
    tailFee P a V r T = 0 := by
  rw [tailFee,hz,Nat.cast_zero,zero_sub,max_eq_left (by apply neg_nonpos.mpr;positivity),mul_zero]

theorem emb_subset (hu : Mid k u) (j : ℕ) :
    (tilesAt j).image (embed k u) ⊆ tilesAt (k+j) := by
  rintro T ht
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
  exact emb_mem_at hu.lt hS

namespace Mid
variable (hu : Mid k u) (g : Mesh P c Q V k)
local notation "C" => (sub V k u)
include hu g

theorem kp_level (hw : FeetOn C w) (j : ℕ) :
    ∑ T ∈ tilesAt (k+j), KP V w T = ∑ T ∈ tilesAt j, KP C w T := by
  rw [← sum_subset (emb_subset hu j) (f:=KP V w) fun T hT hn =>
    Nat.eq_zero_of_not_pos (fun hp => hn (hu.support g hw hT hp)), sum_image (embed_inj k u).injOn]
  apply sum_congr rfl
  intro T hT
  have e := (mem_tilesAt_D.mp hT).1
  rw [KP,KP,hu.on g (show T ∈ tilesAt T.j by rwa [e])]

theorem fees (hw : FeetOn C w) (hs : 3 * V.s ^ P.ζ ≤ size V k) :
    ∑ T ∈ (allTiles P.B V).filter (fun T => T.width V ≤ 3 * V.s ^ P.ζ), tailFee P V.s V w T =
    ∑ T ∈ (allTiles P.B C).filter (fun T => T.width C ≤ 3 * V.s ^ P.ζ), tailFee P V.s C w T := by
  let F := (allTiles P.B C).filter (fun T => T.width C ≤ 3 * V.s ^ P.ζ)
  let E := (allTiles P.B V).filter (fun T => T.width V ≤ 3 * V.s ^ P.ζ)
  have subE : F.image (embed k u) ⊆ E := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    obtain ⟨m,b⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hu.emb_all g m,by rw [width_eq];exact b⟩
  have zero : ∀ T ∈ E, T ∉ F.image (embed k u) → tailFee P V.s V w T = 0 := by
    intro T hT hn
    refine tail_zero g.d1.C0pos.le (le_trans zero_le_one g.toFit.vpos) (Nat.eq_zero_of_not_pos ?_)
    intro hp
    obtain ⟨m,b⟩ := mem_filter.mp hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (hu.inc g hw m hs b hp)
    rw [width_eq] at b
    exact hn (mem_image.mpr ⟨U,mem_filter.mpr ⟨hU,b⟩,rfl⟩)
  change ∑ T ∈ E, tailFee P V.s V w T = ∑ T ∈ F, _
  rw [← sum_subset subE zero,sum_image (embed_inj k u).injOn]
  refine sum_congr rfl ?_
  intro T hT
  rw [tailFee,tailFee,width_eq,KP,KP,hu.on g (mem_allTiles (mem_filter.mp hT).1).2]

end Mid
end FH.C8
#print axioms FH.C8.Mid.fees
