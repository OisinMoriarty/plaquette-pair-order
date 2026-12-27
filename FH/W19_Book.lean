/-
FH.W19_Book. `Spin.Book` for the model with probes on the retained histories and the probed start family (one point of `Asm.AsmP`).
CONDITIONAL on `Probe.ModP` (hypothesis `hMod`). Everything else is used as proved: `W19.startP`, `W13.L.MdP.mdP`, `W18.Probe.lcP`, `W18.Probe.lokP`.
`EarlierT` states `Mod6` and (B₀) for `thin c A`; `thin` changes only Clow and cs, and `Mod6`, Rj, lam and `BLe` do not read them.
-/
import FH.W14_Asm
import FH.W19_Start
import FH.W18_Probe
import FH.W13L_MdP
import FH.Clip_NP_General_Input
import FH.Clip_NP_General_Cut
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.W19
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W14.Probe FH.W14.Asm
open FH.RiskH.NP.Part (keep moves agrees fam)
open FH.RiskH.NP.General (chosen)
open FH.RiskH.NP.Spin (lw Book)

/-- **the statement**: `Book` at stage i for every small strength -/
def BookP : Prop := ∀ {D : Local}, D.Good → ∀ (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
  (S E : Type) [Fintype S] [Fintype E] (c : Cst) (R₀ A B : ℝ) (i : ℕ)
  (u : S → ℝ) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E),
  0 < ε → Even d → 4 ≤ d → 0 ≤ P.τ → R6.cC2 P ≤ c.Cn → c.Ok → (∀ t, 0 ≤ u t ∧ u t ≤ J) →
  (∀ a e, Measurable fun s => ρ' s a e) → (∀ s a e, |ρ' s a e| ≤ B) →
  (∀ v e, Measurable fun s => τ' s v e) → (∀ s v e, |τ' s v e| ≤ B * (1 + (v.1.deg : ℝ))) →
  R6.Th (lw c A) c5 R₀ → FH.RiskH.NP.Track.Bound (lw c A) c5 14 R₀ → RQ.EarlierT b ε P hor d J c R₀ A (i + 1) →
  ∃ l₀ > 0, ∀ lam : ℝ, 0 < lam → lam ≤ l₀ →
    Book (M := MP P hor d J lam u ρ' x) (mGB d J) (moves (pmP P hor d J u ρ' x lam) (chosen 0 d J) KiB) (okS b ε P hor d J c)
      (agrees (pmP P hor d J u ρ' x lam) (chosen 0 d J) agB) A c R₀ (FP b ε P hor d J c lam u ρ' τ' x) i

/-- `Md5` on the retained histories -/
theorem md5_keep {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E] {lam ys : ℝ} {u : S → ℝ}
    {ρ' : ℝ → Ac d → E → ℝ} {x : Fin 4 → Coord S (Pl d) E} (hy : ys ≤ 1 / 8) (a : FH.PF.Md5 (pmP P hor d J u ρ' x lam) (mGB d J) 0 agB (1 / 8)) :
    FH.PF.Md5 (MP P hor d J lam u ρ' x) (mGB d J) 0 (agrees (pmP P hor d J u ρ' x lam) (chosen 0 d J) agB) ys := by
  have k := FH.RiskH.NP.General.cut (d := d) (J := J) (P := P) (g := 0) (hor := hor) le_rfl
  have a' : FH.PF.Md5 (pmP P hor d J u ρ' x lam) (mGB d J) 0 agB ys := ⟨a.ev, a.cut, a.off, a.wm, fun y h => a.tot y (h.trans hy)⟩
  exact FH.RiskH.NP.Part.md (M := pmP P hor d J u ρ' x lam) (S := chosen 0 d J) (FH.RiskH.NP.General.cover 0 d J P hor).ms a'
    ⟨⟨fun Q y ω => a.cut.split Q y ω.1, k.glue, k.C1⟩, fun Q y ω ω' => a.cut.wo_ext Q y ω.1 ω'.1⟩

theorem bookP (hMod : ModP) : BookP := by
  intro D hD b ε P hor d J _ _ S E _ _ c R₀ A B i u ρ' τ' x e0 hd h4 hτ hC hc hu mρ bρ mτ bτ th bd he
  have v := he i (Nat.lt_succ_self i)
  have v0 := he 0 (Nat.succ_pos i)
  have hs : c.ys ≤ 1 / 8 := hc.s.2.2
  have hκ : 0 ≤ c.κ := by have := hc.k; have := le_max_right c.Ccl 0; linarith
  have A0 : 0 ≤ A := v.hc.pos.2.1
  have low : (lw c A).Ok := ⟨hc.c0, hc.k, hc.v, hc.K1, hc.r, hc.n, hc.P, hc.s, hc.pos.1, A0, hc.pos.2.2⟩
  have m0 : Mod6 (keep (pmC d J P hor) (chosen 0 d J)) (mGB d J) (moves (pmC d J P hor) (chosen 0 d J) KiB) (okS b ε P hor d J c) 0
      (agrees (pmC d J P hor) (chosen 0 d J) agB) c c5 R₀ :=
    ⟨v.md.rate, v.md.crude, v.md.geo, v.md.bgeo, v.md.balg, v.md.bconn, v.md.den, v.md.ms, v.md.loc, v.md.gx, v.md.lx, v.md.mx⟩
  have i0 : R6.In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam R₀ 0) 14 (init b ε P hor d J c.κ) :=
    in5C hD b e0 P hor hd h4 c hκ hs 0 (c.lam R₀ 0) v0.st.B
  obtain ⟨l1, p1, h1⟩ := hMod P hor d J S E u ρ' x c c5 R₀ B (okS b ε P hor d J c) hτ hC hs (by unfold c5; norm_num)
    (fun X G h => spn_bal hD b ε P hor c.κ 0 X G h) hu mρ bρ m0
  obtain ⟨l2, p2, h2⟩ := FH.W13.L.MdP.mdP P hor d J S E u ρ' x B hτ hu mρ bρ
  obtain ⟨l3, p3, h3⟩ := startP hD b ε P hor d J S E u ρ' τ' x c (c.lam R₀ 0) B e0 hd h4 hκ (hc.s.1.trans_le hc.s.2.1) hs hu mτ bτ i0
  refine ⟨min l1 (min l2 l3), lt_min p1 (lt_min p2 p3), fun lam l0 hl => ?_⟩
  obtain ⟨a1, a⟩ := le_min_iff.1 hl
  obtain ⟨a2, a3⟩ := le_min_iff.1 a
  have ko : OkC (M := pmC d J P hor) (okS b ε P hor d J c) := spn_ok _ (prim_nonempty b ε P hor d J c.κ)
  exact { md := h1 lam l0 a1
          fi := FH.RiskH.NP.Part.in5 (chosen 0 d J) (h3 lam l0 a3)
          fl := fun Z => FH.W18.Probe.lokP b ε P hor d J S E c lam u ρ' τ' x Z
          ko := ⟨ko.empty, ko.mono, ko.union⟩
          hc := hc
          low := low
          th := th
          h4 := v.h4
          m5 := md5_keep hs (h2 lam l0 a2).1
          bound := bd
          per := v.st.per
          lc := fun k hk => FH.W18.Probe.lcP b ε P hor d J S E c R₀ A lam (i + 1) u ρ' τ' x he k (Nat.lt_succ_of_le hk) }
end FH.W19
#print axioms FH.W19.md5_keep
#print axioms FH.W19.bookP
