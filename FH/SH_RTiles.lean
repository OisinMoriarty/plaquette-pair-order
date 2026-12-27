/-
  Three nonnegative tile charges. The regular cost uses the squared
  raw flux on good tiles and a unit rounding cost. Terminals use the
  bad volume and the weighted excess incidence from test seven.
-/
import FH.SH_RLedger
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset Classical

def fluxCost (P : Params) (h : ℝ) (W : Box) (r : Record) (T : Tile) :=
  (if Bad P h W r T then 0 else flux P W r T ^ 2 / T.width W) + 1 / T.width W

def badCost (P : Params) (h : ℝ) (W : Box) (r : Record) (T : Tile) :=
  if Bad P h W r T then T.width W ^ 3 else 0

def overCost (D C : ℝ) (W : Box) (r : Record) (T : Tile) :=
  if T.width W ≤ 3 * D then T.width W * max 0 (KP W r T - C * T.width W ^ 2) else 0

theorem flux_local (P : Params) (h : ℝ) : LocalCost P (fluxCost P h) := by
  constructor
  · intro W hw r T
    unfold fluxCost Tile.width
    split <;> positivity
  · intro W r I v r' L T hm hf
    rw [fluxCost,fluxCost,emb_width,L.flux hm hf,propext (L.bad hm hf)]

theorem bad_local (P : Params) (h : ℝ) : LocalCost P (badCost P h) := by
  constructor
  · intro W hw r T
    unfold badCost Tile.width
    split <;> positivity
  · intro W r I v r' L T hm hf
    rw [badCost,badCost,emb_width,propext (L.bad hm hf)]

theorem over_local (P : Params) (D C : ℝ) : LocalCost P (overCost D C) := by
  constructor
  · intro W hw r T
    unfold overCost Tile.width
    split
    · exact mul_nonneg (by positivity) (le_max_left _ _)
    exact le_rfl
  · intro W r I v r' L T hm hf
    obtain ⟨-,-,-,-,e,-⟩ := L.raw T hm (mem_inter.1 hf).2
    rw [overCost,overCost,emb_width,KP,KP,e]

theorem bad_total (P : Params) (h : ℝ) (W : Box) (r : Record) (I : Finset Face) :
    ledger P 0 (badCost P h) W r I = badVol P h W r I := by
  simp only [ledger,RS,add_zero,zero_le,and_true, id_eq,badCost,badVol,← sum_filter, filter_filter]

theorem flux_total (hB : 1 ≤ P.B) (hs : (P.B:ℝ) ≤ W.s) (h : ℝ) (r : Record) (I : Finset Face) :
    ledger P 1 (fluxCost P h) W r I ≤ rawSum P h W r I + 12 * W.s ^ 2 := by
  have h0 : 0 ≤ W.s := (Nat.cast_nonneg _).trans hs
  simp only [ledger,RS,add_zero,id_eq,fluxCost]
  rw [sum_add_distrib]
  refine add_le_add ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans (unit_cost hB hs))
  · simp_rw [← ite_not (Bad P h W r _)]
    rw [← sum_filter,filter_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun T hT => by
      obtain ⟨hm,⟨hf,-⟩,hg⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨hm,hf,hg⟩) (by intros;unfold Tile.width;positivity)
  · intros;unfold Tile.width;positivity

#print axioms flux_total
#print axioms bad_total
#print axioms over_local
end FH.QG.SH.R
