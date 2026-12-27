/-
Transfer the bad-tile conditions, including the good root. A single patch costs at most the entire bad volume of the core.
-/
import FH.C8_Crowd
import FH.D_CiteMain17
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


namespace Shared
variable (d : Shared P V k u w r f) (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r)
local notation "C" => (sub V k u)
include d g hr

theorem small (hT : T ∈ allTiles P.B C) (hf : T.f = f) (hb : Bad P P.h₀ C w T) :
    T.width C < V.s ^ P.ζ := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  exact hr.2.2.2.t6a _ (d.touch.core hn hT hf) ((d.bad T hT hf).mp hb)

theorem good (hs : 3 * V.s ^ P.ζ ≤ size V k) (hT : T ∈ tilesAt 0) (hf : T.f = f) :
    ¬ Bad P P.h₀ C w T := by
  intro hb
  have lt := d.small g hr (all_at hT (Nat.zero_le _)) hf hb
  rw [Tile.width,(mem_tilesAt_D.mp hT).1,pow_zero,div_one] at lt
  change size V k < V.s ^ P.ζ at lt
  have s0 : 0 ≤ V.s := le_trans zero_le_one g.toFit.vpos
  linarith [Real.rpow_nonneg s0 P.ζ]

theorem bads (hσ : 0 ≤ P.σ) :
    badVol P P.h₀ C w {f} ≤ V.s ^ (-(9*P.σ)) * (a^2 * V.s^3) := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  let E := (coreTiles P V k).filter (fun p => Bad P P.h₀ p.1 r p.2)
  let F := (allTiles P.B C).filter (fun T => T.f ∈ ({f}:Finset Face) ∧ Bad P P.h₀ C w T)
  have he : ∀ T ∈ F, pair V k u T ∈ E := by
    intro T hT
    obtain ⟨m,hf,hb⟩ := mem_filter.mp hT
    obtain e := mem_singleton.mp hf
    exact mem_filter.mpr ⟨d.touch.core hn m e,(d.bad T m e).mp hb⟩
  have s0 : 0 ≤ V.s := le_trans zero_le_one g.toFit.vpos
  have ep : ∀ p ∈ E, 0 ≤ p.2.width p.1 ^ 3 :=
    fun p hp => pow_nonneg (core_pos g (mem_filter.mp hp).1).le _
  exact (pair_charged (G:=fun p => p.2.width p.1 ^ 3) he ep).trans
    (hr.2.2.2.t6b.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le g.toFit.vpos
      (by linarith)) (by positivity)))
end Shared
end FH.C8
#print axioms FH.C8.Shared.bads
