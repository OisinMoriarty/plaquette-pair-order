/-
  The same cost controls both kinds of leaves. Regular leaves use
  only P5At and the uniform bound for anchors, and raw terminals
  use the constructive kernel estimate.
-/
import FH.SH_RLoss
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {P₀ : Params} {S : State} {C U L : ℝ} {d : ℝ → ℝ} {z : V8 → Record} {w : E12 → ℝ}

theorem anchor_le (P : Params) (h : ℝ) (hs : 0 ≤ W.s) (r : Record) (I : Finset Face)
    (u : Face → ℝ) : kinetic W.s I u ≤ anchorCost P h W r I u :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) weight_nn)
    ((flux_local P h).nonneg hs 1 r I))

theorem regular_le (hσ : 0 < P.σ) (hs : 1 ≤ W.s) (hL : 0 ≤ L) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hD : 0 ≤ D) (hd : ∀ t, 0 ≤ d t) (P₀ : Params) (c : DConst) (h δ : ℝ) (r : Record) (u : Face → ℝ) :
    L * Wc P W.s (peak ∅ u) ≤ loss P₀ c P h δ D C U L d W r ∅ u := by
  have h0 := zero_le_one.trans hs
  have ha := (kinetic_reg h0 u).trans (anchor_le P h h0 r ∅ u)
  have he := A.regular_loss (P := P) hσ hs 0 δ 0 hL
  have hr := mul_nonneg (terminalK_pos P₀ c).le (reserve_nn hC hU hD hd P h h0 r ∅)
  rw [loss,Wc,mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha hL) ?_).trans (le_add_of_nonneg_right hr)
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hL

theorem terminal_le (hσ : 0 < P.σ) (hi : I.Nonempty) (hs : 1 ≤ W.s) (hL : 0 ≤ L)
    (P₀ : Params) (c : DConst) (h δ D C U : ℝ) (d : ℝ → ℝ) (r : Record) (u : Face → ℝ) :
    terminalK P₀ c * reserveT P h D C U d W r I ≤ loss P₀ c P h δ D C U L d W r I u := by
  have h0 := zero_le_one.trans hs
  have ha := (kinetic_nn h0 I u).trans (anchor_le P h h0 r I u)
  have he := A.terminal_loss (P := P) hσ hi hs 0 δ hL (le_refl 0)
  rw [zero_mul] at he
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hL ha) he)

theorem Setup.regular (H : Setup Pal S.P c Q lam h δ x D)
    (n : Node Pal S.P c Q lam h x D W r ∅ u) {e : Ext} (he : e.ok W r)
    (hP : P5At c Pal L S W.s) :
    lower (S.P.p * W.vol - L * Wc S.P W.s (peak ∅ u)) (Zfree S 0 e W r) := by
  have hr : Regular Pal S.P W r u :=
    ⟨n.data.wf,fun a ha => n.half a ha (by simp),fun f => n.data.std f (by simp),
      n.site.imp fun h1 => h1 (by simp) (by simp),n.data.net,n.data.par⟩
  have hp : peak ∅ u ≤ c.hstar := peak_le H.hd.hspos.le fun f hf =>
    (n.anch.whole H.x0.le hf).trans H.low
  exact hP W r u _ e n.near n.size le_rfl he hr (fun f => le_peak u (by simp)) hp

#print axioms regular_le
#print axioms terminal_le
#print axioms Setup.regular
end FH.QG.SH.R
