/-
Transfer the crowding and clock tests by restriction to a single target wall. Moving the root scale introduces no additional action at any level.
-/
import FH.C8_Shared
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


theorem core_size {p : Box × Tile} (hp : p ∈ coreTiles P V k) : p.1.s = size V k := by
  obtain ⟨q,_,e,_⟩ := core_mem.mp hp
  rw [e];rfl

theorem core_pos (g : Mesh P c Q V k) {p : Box × Tile} (hp : p ∈ coreTiles P V k) :
    0 < p.2.width p.1 := by
  have h : 0 < V.s := by linarith [g.toFit.vpos]
  rw [Tile.width,core_size hp,size]
  positivity


namespace Shared
variable (d : Shared P V k u w r f) (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r)
local notation "C" => (sub V k u)
include d g hr

theorem t7 (hs : 3 * V.s ^ P.ζ ≤ size V k) :
    ∑ T ∈ (allTiles P.B V).filter (fun T => T.width V ≤ 3 * V.s ^ P.ζ),
      tailFee P V.s V (raw w f) T ≤ V.s ^ (-10 * P.σ) * (a^2 * V.s^3) := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  have m := d.touch.mid hn
  let F := (allTiles P.B C).filter (fun T => T.width C ≤ 3 * V.s ^ P.ζ)
  let E := (coreTiles P V k).filter (fun p => p.2.width p.1 ≤ 3 * V.s ^ P.ζ)
  let G := fun p : Box × Tile => tailFee P V.s p.1 r p.2
  have h0 : ∀ p ∈ E, 0 ≤ G p := fun p hp =>
    mul_nonneg (core_pos g (mem_filter.mp hp).1).le (le_max_left _ _)
  have he : ∀ T ∈ F.filter (fun T => T.f = f), pair V k u T ∈ E := by
    intro T hT
    obtain ⟨hm,hf⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨d.touch.core hn (mem_filter.mp hm).1 hf,(mem_filter.mp hm).2⟩
  have s0 : 0 ≤ V.s := le_trans zero_le_one g.toFit.vpos
  rw [m.fees g d.feet hs]
  refine le_trans (le_trans (le_of_eq ?_) (pair_charged he h0)) hr.2.2.2.t7
  change ∑ T ∈ F, tailFee P V.s C (raw w f) T = _
  rw [← sum_subset (filter_subset (fun T => T.f = f) F)
      (f:=tailFee P V.s C (raw w f)) (fun T mt nt =>
        tail_zero g.d1.C0pos.le s0 (notKP _ _ (fun h => nt (mem_filter.mpr ⟨mt,h⟩))))]
  refine sum_congr rfl ?_
  intro T ht
  obtain ⟨hm,hf⟩ := mem_filter.mp ht
  rw [tailFee,d.eqKP (mem_filter.mp hm).1 hf]
  rfl

theorem root (hs : 3 * V.s ^ P.ζ ≤ size V k) (hσ : 0 ≤ P.σ) :
    RootTests P 1 (1*P.C₀) P.ζ (V.s ^ (-(9*P.σ)) * (a^2 * V.s^3)) (a^2 * V.s^3) V (raw w f) := by
  have nd := hr.2.2.2.t3.1.sublist d.clock
  have hgap := log_gaps (q:=qAp P V.s) (Real.exp_pos _).le hr.2.2.2.t3.1 nd d.clock.subset
  refine ⟨d.t2 g hr,⟨⟨nd,cap_triv (QG.SH.B.raw_half d.half f) _⟩,
    fun t ht => hr.2.2.2.t3.2 t (d.clock.subset ht)⟩,?_,?_⟩
  · rw [one_mul];exact hgap.trans hr.2.2.2.t4
  · rw [one_mul]
    have s0 : 0 ≤ V.s := le_trans zero_le_one g.toFit.vpos
    refine (d.t7 g hr hs).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le g.toFit.vpos
      (by linarith)) (by positivity)

end Shared
end FH.C8
#print axioms FH.C8.Shared.root
