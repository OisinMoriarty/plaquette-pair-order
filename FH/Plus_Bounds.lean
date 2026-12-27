/-
All-stage unmarked comparison. Costs on the two sides each use half the allowed volume.
-/
import FH.Proof_Zero
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}


open FH.HI
open FHG (Fix3 Par)
open FHGR.U (LC2)
open FH.R6.CN (Realized)

theorem pay_weight (P : Params) (g : ℝ) (Q : Box) (w w' : Word) (L : List Timed)
    {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) {φ : History → ℝ} {C : ℝ}
    (h : ∀ ω, φ ω ≤ C) :
    er (Real.exp (-C)) * weight P g 0 φ Q w w' L ts ev ≤
      weight P g 0 0 Q w w' L ts ev := by
  unfold weight
  simp only [Pi.zero_apply, add_zero]
  split_ifs
  · rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le,
      mul_left_comm, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (zero_le _)
    linarith [h ⟨w, allActs L ts ev⟩]
  · simp

theorem pay_open (P : Params) (g : ℝ) (Q : Box) (l : Record) {Φ : FHG.MPot} {C : ℝ}
    (h : ∀ ω, FHG.PhiOnM Φ Q .open_ [] ω ≤ C) :
    er (Real.exp (-C)) * FHG.Zo P g 0 Φ .open_ Q l ≤ Zcirc P g 0 0 Q l := by
  unfold FHG.Zo FHG.ZoF FHG.kernelF Zcirc kernel
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ts => ?_
  rw [mul_one]
  exact pay_weight P g Q _ _ _ ts ev h

theorem pay_torus {M : PM} {X : Finset M.Cell} (U : Pot M) (ν : Measure M.Hist) {C : ℝ}
    (h : ∀ ω, -C ≤ (U.on X 0 ω ∅).re) :
    er (Real.exp (-C)) * ν Set.univ ≤
      ∫⁻ ω, er (Real.exp (U.on X 0 ω ∅).re) ∂ν := by
  rw [← lintegral_const]
  exact lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h ω)))

theorem pay_prices (a s : ℝ) (x : ℝ≥0∞) :
    er (Real.exp (-((a + 1) * s ^ 3))) * x =
      er (Real.exp (-(s ^ 3 / 2))) * (er (Real.exp (-(s ^ 3 / 2))) *
        (er (Real.exp (-(a * s ^ 3))) * x)) := by
  simp only [← mul_assoc, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m Clow : ℝ}
         {rk : FHG.RankRule} {Ccl ccl : ℝ} {k : ℕ}

theorem c13_of_costs
    (h : LC2 rk (FH.P.modelP D (FH.R6.prefB D b cst)) F q μ m k g Ccl ccl Clow)
    (hg : 0 ≤ g) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool)
    (heq : (cq cst F q).Rj q.R₀ k = FHG.Rj F q k)
    (hopen : ∀ V : CbB d J, FHG.Rj F q k ≤ V.1.s → V.1.s ≤ 2 * FHG.Rj F q k →
      ∀ ω, FHG.PhiOnM ((FH.P.modelP D (FH.R6.prefB D b cst)).pref F q μ k FHG.Fld.zero g)
        V.1 .open_ [] ω ≤ V.1.s ^ 3 / 2)
    (htor : ∀ V : CbB d J, FHG.Rj F q k ≤ V.1.s → V.1.s ≤ 2 * FHG.Rj F q k →
      ∀ ω, -(V.1.s ^ 3 / 2) ≤
        ((FH.R6.stB D b cst F q μ m d J hor g k).1.on (cls' V.1) 0 ω ∅).re) :
    C13At g ((cq cst F q).Rj q.R₀ k) (Clow + 1) (FH.R6.stB D b cst F q μ m d J hor g k).1 := by
  rw [heq]
  intro V e hlo hhi ha _
  change CbB d J at V
  change ExB d J at e
  change adC (Pm' D F q μ m) g V.1 e at ha
  refine ⟨adm_net ha,fun hr => ?_⟩
  have h₁ := (h V.1 (rcB V.1 e) .open_ V.2.1 hlo hhi ha.2.2 (rcB_half V.1 e) trivial).2
  have h₂ := pay_open (Pm' D F q μ m) g V.1 (rcB V.1 e) (hopen V hlo hhi)
  rw [unmarked_mass (V:=V) (hor:=hor) ha hr] at h₂
  apply restore_net ha hg
  change er (Real.exp (-((Clow + 1) * V.1.s ^ 3))) * _ ≤ _
  rw [pay_prices]
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h₁ (zero_le _)) h₂) (zero_le _))
    (pay_torus _ _ (htor V hlo hhi))

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.c13_of_costs

