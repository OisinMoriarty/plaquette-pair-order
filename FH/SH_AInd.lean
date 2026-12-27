/-
  Induction for Operation A. It stops upon reaching either a regular
  box (ratio hypothesis) or a box in a fixed compact range of sizes.
-/
import FH.SH_ALoss
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P₀ : Params} {c : DConst} {Pal : Palette} {S : State}
    {Q W : Box} {lam r : Record} {a R δ M L K : ℝ} {i : ℕ}
    {I : Finset Face} {u : Face → ℝ}

theorem weaken {p x y : ℝ} {Z : ℝ≥0∞} (h : x ≤ y) (hx : lower (p - x) Z) :
    lower (p - y) Z := le_trans (by exact_mod_cast sub_le_sub_left h p) hx

def Short (P₀ : Params) (c : DConst) (Pal : Palette) (R K : ℝ) : Prop :=
  ∀ (S : State), MOk P₀ c S → Supp S.Φ →
    ∀ {Q lam a δ M}, Setup Pal S.P c Q lam a R δ M →
    ∀ {i W r I u}, Node Pal S.P c Q lam a R δ M i W r I u →
      W.s < 2 * R → ∀ {e : Ext}, e.ok W r →
        lower (S.P.p * W.vol - K * timeFactor δ) (Zfree S 0 e W r)

theorem Setup.bound (H : Setup Pal S.P c Q lam a R δ M)
    (hS : MOk P₀ c S) (hE : Supp S.Φ) (hK : 0 ≤ K) (hT : Short P₀ c Pal R K)
    (hL : 0 ≤ L) (hRat : DR.RatioBelowv c Pal S L Q.s)
    (n : Node Pal S.P c Q lam a R δ M i W r I u)
    (hroot : W.s < Q.s ∨ I.Nonempty) {e : Ext} (he : e.ok W r) :
    lower (S.P.p * W.vol - loss S.P K δ L a W.s I) (Zfree S 0 e W r) := by
  induction hJ : lastLevel S.P.B W.s using Nat.strong_induction_on
      generalizing i W r I u e with
  | h j ih =>
    have hσ := hS.exp.σpos
    have hs : 1 ≤ W.s := by linarith [H.Rbig,n.size]
    obtain ⟨Y,An,em,nn⟩ := n.base
    rcases eq_empty_or_nonempty I with rfl | hI
    · have reg : Regular Pal S.P W r u := ⟨nn.wf, n.half, fun f => nn.reg f (notMem_empty _),
        nn.site.imp fun h1 h2 => h1 (notMem_empty _) (notMem_empty _) h2, nn.net, nn.par⟩
      have hlt := hroot.resolve_right (by simp)
      refine weaken (regular_loss hσ hs _ _ _ hL)
        (hRat W r u _ e nn.near (H.cut.trans n.size) hlt he reg (fun f => ?_) (H.tiny W.s n.size).2)
      exact n.anch.whole (rate_nn H.ha _) (notMem_empty _)
    rcases lt_or_ge W.s (2 * R) with hsmall | hlarge
    · exact weaken (terminal_loss hσ hI hs a δ hL hK) (hT S hS hE H n hsmall he)
    have hh : 2 * (S.P.B:ℝ) ≤ W.s := by linarith [H.cut]
    let x (v : V8) := S.P.p * (ch W v).vol - loss S.P K δ L a (W.s/2) (junior I v)
    have hspl := H.step hS hE n hlarge hI he x (fun v r' u' n' => by
      have hj : lastLevel S.P.B (ch W v).s < j := by
        rw [← hJ, last_half H.B_pos hh, ch_s]
        exact Nat.lt_succ_self _
      have hlt : (ch W v).s < Q.s := by
        rw [ch_s]
        have hQ : 0 ≤ Q.s := by
          by_contra! h
          have := div_neg_of_neg_of_pos h (show 0 < (2:ℝ)^i by positivity)
          linarith [nn.s]
        have := div_le_self hQ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))
        linarith [nn.s]
      have h := ih _ hj n' (Or.inl hlt) (e := .open_) trivial rfl
      rwa [ch_s] at h)
    dsimp only [x] at hspl
    rw [sum_sub_distrib, ← mul_sum, vol_sum (H.control n hlarge).big, sub_sub] at hspl
    exact weaken (loss_step hσ hI (by linarith) a δ hL hK) hspl

#print axioms Setup.bound
end FH.QG.SH.A
