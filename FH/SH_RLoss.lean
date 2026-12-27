/-
  Sum the energy, regular-box cost, slot penalty and terminal
  reserve in one inequality. The cost for regular boxes with zero
  reference anchor pays the super-area power and all gluing costs.
-/
import FH.SH_REnergy
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {C U L : ℝ} {d : ℝ → ℝ} {z : V8 → Record} {w : E12 → ℝ}

open Finset

def anchorCost (P : Params) (h : ℝ) (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) :=
  kinetic W.s I u + 8 * weight * ledger P 1 (fluxCost P h) W r I

def loss (P₀ : Params) (c : DConst) (P : Params) (h δ D C U L : ℝ) (d : ℝ → ℝ)
    (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) :=
  L * anchorCost P h W r I u + A.loss P 0 δ L 0 W.s I +
    terminalK P₀ c * reserveT P h D C U d W r I

theorem anchor_step (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (hi : I.Nonempty) (hs : cut P h W r I) (links : ∀ v, Link P W r I v (z v))
    (wire : Wiring P W r I w) :
    ∑ v, anchorCost P h (ch W v) (z v) (A.junior I v) (A.anchorsFor u w v) ≤
      anchorCost P h W r I u := by
  have ctl := H.control n hi hs
  obtain ⟨e,corr,he⟩ := correction H.B_pos hi hs
  have hl := (flux_local P h).distribute ctl.big H.B_pos hs.1 links
    (j := 1) (k := 2) (by intro i;omega)
  have hk := energy_step ctl corr wire hi
  have h0 : 0 ≤ 8 * weight := mul_nonneg (by norm_num) weight_nn
  unfold anchorCost
  rw [sum_add_distrib,← mul_sum]
  linarith only [hk,mul_le_mul_of_nonneg_left he h0,mul_le_mul_of_nonneg_left hl h0]

theorem loss_congr {r' r''} (L' : Link P W r I v r') (L'' : Link P W r I v r'')
    (P₀ : Params) (c : DConst) (h δ D C U L : ℝ) (d : ℝ → ℝ) (u' : Face → ℝ) :
    loss P₀ c P h δ D C U L d (ch W v) r' (A.junior I v) u' =
      loss P₀ c P h δ D C U L d (ch W v) r'' (A.junior I v) u' := by
  rw [loss,loss,reserve_congr L' L'',anchorCost,anchorCost,(flux_local P h).congr L' L'']

theorem loss_step (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (P₀ : Params) (hi : I.Nonempty) (hs : cut P h W r I) (links : ∀ v, Link P W r I v (z v))
    (wire : Wiring P W r I w) (hσ : 0 < P.σ) (hc : 0 ≤ C) (hu : 0 ≤ U) (hL : 0 ≤ L) (d : ℝ → ℝ) :
    ∑ v, loss P₀ c P h δ D C U L d (ch W v) (z v) (A.junior I v) (A.anchorsFor u w v) +
      A.splitLoss P δ W.s ≤ loss P₀ c P h δ D C U L d W r I u := by
  have h1 := mul_le_mul_of_nonneg_left (anchor_step H n hi hs links wire) hL
  have h2 := A.loss_step hσ hi (by linarith [H.size n] : 0 < W.s) 0 δ hL (le_refl 0)
  have h3 := mul_le_mul_of_nonneg_left (reserve_step H n hi hs links hc hu d)
    (terminalK_pos P₀ c).le
  simp only [loss,ch_s]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [h1,h2,h3]

#print axioms loss_step
#print axioms loss_congr
end FH.QG.SH.R
