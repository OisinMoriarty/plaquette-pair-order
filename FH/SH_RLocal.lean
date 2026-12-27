/-
  A local correction scale e. The first level of the raw-flux sum
  suffices to pay e² times one child's volume. Every first-level raw
  flux and the unit rounding error are bounded by e times its area.
-/
import FH.SH_RPeak
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
variable {e : ℝ}

structure Correction (P : Params) (W : Box) (r : Record) (I : Finset Face) (e : ℝ) : Prop where
  nn : 0 ≤ e
  one : 1 ≤ e * (W.s / 2)^2
  raw : ∀ v f, tch v f → f ∈ I → |flux P W r (A.quarter v f)| ≤ e * (W.s / 2)^2

theorem correction (hB : 0 < P.B) (hi : I.Nonempty) (hs : cut P h W r I) :
    ∃ e, Correction P W r I e ∧ e^2 * (W.s/2)^3 ≤
      ledger P 1 (fluxCost P h) W r I - ledger P 2 (fluxCost P h) W r I := by
  have hw : 0 < W.s := by
    have : (0:ℝ) < P.B := by exact_mod_cast hB
    linarith [hs.1]
  let t := W.s/2
  have ht : 0 < t := by unfold t; positivity
  let b := ledger P 1 (fluxCost P h) W r I - ledger P 2 (fluxCost P h) W r I
  have hh (v f) (hv : tch v f) (hf : f ∈ I) : flux P W r (A.quarter v f)^2 + 1 ≤ t*b := by
    have hm : A.quarter v f ∈ allTiles P.B W := emb_mem hB hs.1 v (FH.X.top_mem _ _ _)
    have he : (A.quarter v f).f ∈ I := by rw [A.quarter,emb_f];exact hf
    have hj : (A.quarter v f).j = 1 := by rw [A.quarter,emb_j]
    have hd := (flux_local P h).take hw.le hm he hj r
    have hd' : (A.quarter v f).width W = t := by rw [A.quarter,emb_width,Tile.width,ch_s];simp [t]
    rw [fluxCost,if_neg (hs.2 v f hv hf),hd',← add_div] at hd
    rw [mul_comm]
    exact (div_le_iff₀ ht).1 hd
  obtain ⟨g,hg⟩ := hi
  have hn : (univ.filter fun v => tch v g).Nonempty :=
    card_pos.1 (by rw [A.four];decide)
  obtain ⟨v,hv⟩ := hn
  have h1 : 1 ≤ t*b := by linarith only [hh v g (mem_filter.1 hv).2 hg,sq_nonneg (flux P W r (A.quarter v g))]
  let e := √(t*b) / t^2
  have he : e * (W.s/2)^2 = √(t*b) := div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')
  refine ⟨e,⟨by unfold e; positivity,by rw [he];exact Real.le_sqrt_of_sq_le (by simpa using h1),
    fun v f hv hf => ?_⟩,?_⟩
  · rw [he]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith only [hh v f hv hf])
  change (√(t*b) / t^2)^2 * t^3 ≤ b
  rw [div_pow,Real.sq_sqrt (zero_le_one.trans h1)]
  exact le_of_eq (by field_simp)

#print axioms correction
end FH.QG.SH.R
