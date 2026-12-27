/-
The abstract absolute and spin inequalities apply at the actual stage
k, including k=0. The target is a pair of initial partition functions.
-/
import FH.Clip_NP_Spin_Book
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

variable (u : Book mG Ki ok agree A c R₀ F i)
include u

theorem Book.one (hk : k ≤ i+1)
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
  have dp := del_pos u.hc u.th.h1 k
  have ni : ‖e3 (Complex.I * h)‖ ≤ c.del R₀ k := by
    rw [e3_norm,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith
  obtain ⟨z0,z1,z2⟩ := S1_abs u.md u.ko u.hc u.th.h1 u.th.h2 (u.pre hk)
    (stage_ne u.md u.hc u.th.h1 F k) u.m5 hT hw0 mK hK hs hh hh2 hw
  rw [u.trace hk 0 (by rw [norm_zero]; exact dp.le)] at z1
  rw [u.trace hk _ ni] at z2
  exact ⟨_,z0,z1,z2⟩

theorem Book.two (hk : k ≤ i+1)
    (hT : TopR M ok g (stage c R₀ F k).1 c.r₀ (c.Rj R₀ (k-1)) c.Ccl c.ccl)
    (hw0 : ∀ ω, M.w 0 ω = 1) {C : ℝ}
    (hK : ∀ G, ∫⁻ _ω, er (Real.exp (0:ℝ)) ∂M.mu g G ≤ er (Real.exp (C * Fintype.card M.Cell)))
    (hs : 1 ≤ M.mu g ∅ Set.univ) {Θ} (a : SpinFac F c.κ N Θ) (hn : 2^k ≤ N) :
    let V : ℝ := Fintype.card M.Cell
    let b := V * Real.exp (-(c.lam R₀ k * 2 ^ k))
    ∃ Z : ℝ, 0 < Z ∧ ‖Zrep (Pot.zero M) F 0 - Z‖ ≤ Z * (Real.exp b - 1) ∧
      ‖Zrep (Pot.zero M) (mulF F Θ) 0 - Z‖ ≤ Z * (Real.exp b - 1) := by
  obtain ⟨p',e'⟩ := u.spin a hk hn
  exact two_cmp u.md u.ko u.hc u.th.h1 u.th.h2 (u.pre hk)
    (stage_ne u.md u.hc u.th.h1 _ _) u.m5 hT hw0 hK hs
    (sim_stage (mulF_sim a) c R₀ k hn).1 p' (stage_ne u.md u.hc u.th.h1 _ _)
    (u.trace hk 0 (by rw [norm_zero]; exact (del_pos u.hc u.th.h1 _).le)) e'

end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.Book.one
#print axioms FH.RiskH.NP.Spin.Book.two
