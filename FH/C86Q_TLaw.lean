/-
C86Q_TLaw. `Q84.LawA` for `C86Q.path` from bounds at the retained histories.

`law_T`: the threshold precedes ε, the volume, N and the couplings. The law
holds for EVERY nonnegative f with the weighted sums (H8), so the field side
may choose the book. CONDITIONAL on `EarlierT` (from TestBridge) and `RestT`
((H12), `Exact` with `ExactBounds`).
-/
import FH.C86Q_TIdent
import FH.K8_Supply

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open RQ (EarlierT)
open FH.C86Q.Wire (H9T Sums RestT)
open FH.HR (dlt)
open FH.B86T (jetC Large)

theorem H9T.mono {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}
    {q : Couplings b ε hor d} {h₂ : 2 ≤ d} {Cs e e' : ℝ} (h : H9T b ε P hor d J c R₀ N q h₂ Cs e) (he : e ≤ e') :
    H9T b ε P hor d J c R₀ N q h₂ Cs e' := by
  intro k hk i s t a1 a2 a3 a4 n x a5 a6 a7 γ hγ G z
  refine (h k hk i s t a1 a2 a3 a4 n x a5 a6 a7 γ hγ G z).trans ?_
  unfold FH.HR.varpi
  exact add_le_add_left (min_le_min_right _ he) _

set_option maxHeartbeats 1000000 in
theorem law_T {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs e M η : ℝ), 2 ≤ M → RestT b ε P hor d J c R₀ N q h₂ Cs e M η →
      ∀ (β μ : ℝ), β = D.τ * J → ∀ r : FH.Q84.Rates, r.Cs = Cs → r.cs = 1/2 → 3 ≤ r.shifts →
      ∀ (f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hf : ∀ a, 0 ≤ f a), Sums b ε P hor d J c R₀ N f →
        FH.Q84.LawA D ⟨R₀, ε, d, β, μ⟩ (path b ε P hor d J c R₀ N q h₂) (book f hf : FH.J86.Book d J (Lab' b ε P hor d J c R₀ N)) (FH.J86.E.nearby J) M c.ν (small c e R₀) η r := by
  obtain ⟨R1,r1,H1⟩ := FH.K8.supply hD c hc A hA
  obtain ⟨R6,h6⟩ := eventually_atTop.1 (FH.B86T.large (jetC c.Cv 0) (67+9+(0:ℕ)) hc.n.1)
  obtain ⟨R7,h7⟩ := eventually_atTop.1 (FH.B86T.large (jetC c.Cv 10) (67+9+(10:ℕ)) hc.n.1)
  refine ⟨max R1 (max R6 R7), r1.trans (le_max_left _ _), ?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he q h₂ Cs e M η hM hr β μ hβ r hCs hcs hsh f hf0 hf8
  simp only [max_le_iff] at hR
  obtain ⟨g1,g6,g7⟩ := hR
  have hR1 : 1 ≤ R₀ := r1.trans g1
  have S := H1 R₀ g1 ε b P hor d J e0 hσ hτ hd h4 N hN he
  have hm : AllMom b ε P hor d J c R₀ N := S.mom
  have hs : AllMeasT b ε P hor d J c R₀ N := fun r ρ τ hp => S.meas r ρ τ hp
  have hloc : LocT b ε hor d q h₂ P J c R₀ N := S.loc q h₂ hr.local_
  have h8 : H8T b ε P hor d J c R₀ N := by
    obtain ⟨g,_,hg,_⟩ := S.book
    exact ⟨g, fun r ρ τ hp a γ hγ G => hg.dom r ρ τ hp a γ hγ G, hg.2⟩
  have hprob := S.prob
  set δ := small c e R₀ with hδ
  have δ0 : 0 ≤ δ := small_nn hc hR1
  have h9 := H9T.mono hr.h9 (le_max_left e _ : e ≤ δ)
  have hd0 : dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hd10 : 4 * 2^10 * dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  have C0 : 0 ≤ Cs := hCs ▸ r.Cs_pos.le
  have eff (k : ℕ) : AllEff b ε P hor d J c R₀ N q h₂ k := fun n x δ' hp ch =>
    S.eff q h₂ _ k (part_probes q h₂ hD k n x hp.mono ch)
  have hTl := RQ.law_ae b ε P hor d J c R₀ N
  refine ⟨hβ, fun k hk => wfA q h₂ hD he hm hloc h9 hc.n.1 δ0 C0 hs hprob hk, fun i k γ => count_nn q h₂ i k γ,
    left q h₂ hD he hm hloc h9 hc.n.1 δ0 C0, hr.eta, fun k hk => ?_, fun k hk i s t a1 a2 a3 a4 => ?_, ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨X,hX,hX'⟩ := hr.exact_ k hk
    exact probes q h₂ hD he hm hs hloc h8 (h6 R₀ g6) h9 hc.n.1 δ0 C0 hR1 hk (eff k) hX hX' hM hd0
  · rw [hCs, hcs]
    exact hTl.mono fun γ hγ => modulus q h₂ hD he hm hloc h9 hk i s t a1 a2 a3 a4 γ hγ
  · intro z s
    refine (book_h8 f hf0 (δ := dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10) (fun z S hS =>
      hf8 10 0 z S (h7 R₀ g7) fun a ha => ⟨Nat.zero_le _, hS a ha⟩) z s).trans hd10
  · exact (FH.J86.E.nearby_card J).trans hsh
  · exact time_law q h₂ hD he hm hk

#print axioms law_T
end FH.C86Q.TT
