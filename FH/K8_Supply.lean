/-
K8_Supply. Everything the law of the concrete path needs from the stages, at the retained histories
`TT.Ts d J` = chosen 0 d J, from `RQ.EarlierT` alone and with ONE threshold R₁, chosen before R₀, the volume, N and the
probes (probe constant 8). The path and the law are the original ones; measurability is that of `potN` on the subtype.
Combines RQ.keepT, RQ.locatedT and K8.with_book.
-/
import FH.K8_Wire
import FH.RQ_Need
import FH.C86Q_TWindows
open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.K8
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z
open FH.C86Q (Couplings Wins noRead EffInt)
open FH.C86Q.TT (AllMom LocT Ts)
open FH.W13.Repairs (LocalC)
open RQ (EarlierT)

/-- the supply at one point -/
structure Supply {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop where
  mom : AllMom b ε P hor d J c R₀ N
  meas : ∀ {T' E : Type} [Fintype T'] [Fintype E] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 →
      ∀ a, Jet.Coord fun γ : Ts d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ.1 ∅
  loc : ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d), LocalC q → LocT b ε hor d q h₂ P J c R₀ N
  eff : ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {E : Type} [Fintype E] (F : Wins d E) (k : ℕ),
    Interface.Probes b ε hor d J (noRead J) (F.O q h₂ k) (F.V q h₂ k) 8 → EffInt b ε hor d q h₂ P J c R₀ N F k
  zeff : 0 < Interface.Zeff b ε P hor d J c R₀ N
  prob : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)
  book : Booked b ε P hor d J c R₀ N 8

theorem supply {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → Supply b ε P hor d J c R₀ N := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,-,H2⟩ := RQ.locatedT hD c hc A hA
  obtain ⟨R₃,-,H3⟩ := with_book hD c hc A 8 hA
  refine ⟨max R₁ (max R₂ R₃),h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he
  simp only [max_le_iff] at hR
  obtain ⟨h,o⟩ := H1 R₀ hR.1
  have k := fun {T' E : Type} [Fintype T'] [Fintype E] (r : Readout J T') ρ τ hp =>
    o ε b P hor d J e0 hσ hd h4 T' E r ρ τ hp N hN he
  have z := RQ.law_okT hτ (k _ _ _ (FH.B86T.Phys.none_probes b ε hor d J (by norm_num)))
  exact ⟨fun r ρ τ hp => FH.C86Q.TT.momP_of (k r ρ τ hp).out,fun r ρ τ hp => (k r ρ τ hp).onT.2.1,
    fun q h₂ hq _ _ F i e lo hi => H2 R₀ hR.2.1 ε b P hor d J e0 hσ hd h4 N hN he q h₂ hq _ F i e lo hi,
    fun q h₂ _ _ F i hp => RQ.eff_intT ⟨_,hp⟩ hτ (k _ _ _ hp),z.1,z.2,
    H3 R₀ hR.2.2 ε b P hor d J e0 hσ hd h4 N he⟩
end FH.K8
#print axioms FH.K8.supply
