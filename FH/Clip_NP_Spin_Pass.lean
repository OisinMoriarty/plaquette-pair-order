/-
Lift both conclusions back from the retained model. The unrestricted
TopR is left exactly as supplied by the separate top bridge.
-/
import FH.Clip_NP_Spin_Tests
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG (er)
open scoped ENNReal NNReal
noncomputable section
namespace FH.RiskH.NP.Spin
open FH.PF FH.HY FH.RiskH.NP.Part FH.RiskH.Part
open FH.R6.CN (LCrS LokS)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {A C₅ R₀ : ℝ}
  {U : Pot M} {F : Fam M g} {i k N : ℕ}

variable {E : M.Ext → Prop} {S : Set M.Hist} (v : Cover M g S E)
  (p : Book (M:=keep M S) mG (moves M S Ki) ok (agrees M S agree) A c R₀ (fam S F) i)
include v p

omit p in
theorem stage_top
    (hT : TopR M ok g (stage c R₀ F k).1 c.r₀ (c.Rj R₀ (k-1)) c.Ccl c.ccl) :
    TopR (keep M S) ok g (stage c R₀ (fam S F) k).1 c.r₀ (c.Rj R₀ (k-1)) c.Ccl c.ccl := by
  rw [v.stage]; exact Spin.top v hT

theorem one (hk : k ≤ i+1)
    (hT : TopR M ok g (stage c R₀ F k).1 c.r₀ (c.Rj R₀ (k-1)) c.Ccl c.ccl)
    (hw0 : ∀ ω, M.w 0 ω = 1) {K : M.Hist → ℝ} (mK : Measurable K) {C : ℝ}
    (hK : ∀ G, ∫⁻ ω, er (Real.exp (K ω)) ∂M.mu g G ≤ er (Real.exp (C * Fintype.card M.Cell)))
    (hs : 1 ≤ M.mu g ∅ Set.univ)
    {h : ℝ} (hh : |h| ≤ c.del R₀ k / 2) (hh2 : h ^ 2 ≤ 1 / 4)
    (hw : ∀ ω, ‖M.w (e3 (Complex.I * h)) ω‖ ≤ Real.exp (2 * h ^ 2 * K ω)) :
    let V : ℝ := Fintype.card M.Cell
    let b := V * Real.exp (-(c.lam R₀ k * 2 ^ k))
    ∃ Z : ℝ, 0 < Z ∧ ‖Zrep (Pot.zero M) F 0 - Z‖ ≤ Z * (Real.exp b - 1) ∧
      ‖Zrep (Pot.zero M) F (e3 (Complex.I * h))‖ ≤
      Z * Real.exp (e2S c R₀ k * h ^ 2 * V / 2 + 2 * h ^ 2 * ((C + 2) * V) + b) := by
  have e := p.one hk (stage_top v hT) (fun ω => hw0 ω.1) (K:=fun ω => K ω.1)
    (mK.comp measurable_subtype_coe) (C:=C)
    (fun G => (lint_le v.ms (M.mu g G) (fun ω => er (Real.exp (K ω)))).trans (hK G))
    (full v hs) hh hh2 (fun ω => hw ω.1)
  rw [zero v,zero v] at e
  exact e

theorem two (hk : k ≤ i+1)
    (hT : TopR M ok g (stage c R₀ F k).1 c.r₀ (c.Rj R₀ (k-1)) c.Ccl c.ccl)
    (hw0 : ∀ ω, M.w 0 ω = 1) {C : ℝ}
    (hK : ∀ G, ∫⁻ _ω, er (Real.exp (0:ℝ)) ∂M.mu g G ≤ er (Real.exp (C * Fintype.card M.Cell)))
    (hs : 1 ≤ M.mu g ∅ Set.univ) {Θ} (a : SpinFac F c.κ N Θ) (hn : 2^k ≤ N) :
    let V : ℝ := Fintype.card M.Cell
    let b := V * Real.exp (-(c.lam R₀ k * 2 ^ k))
    ∃ Z : ℝ, 0 < Z ∧ ‖Zrep (Pot.zero M) F 0 - Z‖ ≤ Z * (Real.exp b - 1) ∧
      ‖Zrep (Pot.zero M) (mulF F Θ) 0 - Z‖ ≤ Z * (Real.exp b - 1) := by
  have e := p.two hk (stage_top v hT) (fun ω => hw0 ω.1) (C:=C)
    (fun G => (lint_le v.ms (M.mu g G) (fun _ => er (Real.exp (0:ℝ)))).trans (hK G))
    (full v hs) (spin a) hn
  rw [zero v,Spin.mul_zero v] at e
  exact e

end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.one
#print axioms FH.RiskH.NP.Spin.two
