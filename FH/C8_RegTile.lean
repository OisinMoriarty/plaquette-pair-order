/-
The elementary count uses the exact two parity letters and the regular flux tolerance of four.
-/
import FH.C8_Single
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
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}
variable {y₁ : ℝ}
variable {z : ℝ} {p : ℕ × ℕ}


theorem flux_abs (h : RegFace Pal P W w T.f z) (ht : T ∈ allTiles P.B W) (hz : |z| ≤ A) :
    |flux P W w T| ≤ A * T.width W ^ 2 + 4 := by
  have e := abs_add_le (flux P W w T - z * T.width W^2) (z * T.width W^2)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (sq_nonneg (T.width W))] at e
  linarith [h.r1 T ht rfl,mul_le_mul_of_nonneg_right hz (sq_nonneg (T.width W))]

theorem elementary (h : RegFace Pal P W w T.f z) (hn : (P.B:ℝ) ≤ W.s)
    (hB : 0 < P.B) (ht : T ∈ tilesAt (lastLevel P.B W.s)) (hf : T.f.temporal = false)
    (hz : |z| ≤ A) :
    (KP W w T : ℝ) ≤ (A + 6*((P.B:ℝ)^2)⁻¹) * T.width W ^ 2 := by
  obtain ⟨⟨F,π,s,hp⟩,_⟩ := h.lat hf _ ht rfl
  have l := hp.length_eq
  rw [List.length_map] at l
  have len : ((portLetters F π s).length:ℝ) ≤ F.natAbs+2 := by exact_mod_cast port_len F π s
  have dn : sumDn (onTile W w T) = -F := by
    rw [← port_dn F π s,← (hp.map dnL).sum_eq,List.map_map];rfl
  have atT : T ∈ allTiles P.B W := all_at ht le_rfl
  have fl := flux_abs h atT hz
  rw [flux_lat P _ _ hf,dn,Int.cast_neg,neg_neg] at fl
  have n : ((F.natAbs:ℕ) : ℝ) = |(F:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have b := (all_mem hB hn atT).2.2.2
  have two : (1:ℝ) ≤ ((P.B:ℝ)^2)⁻¹ * T.width W ^ 2 := by
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    gcongr
  rw [KP,l]
  linarith

end FH.C8
#print axioms FH.C8.elementary
