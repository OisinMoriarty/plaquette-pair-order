/-
Reduction of C13 at stage zero to a comparison of positive measures.
The equality of the torus kernel mass and the ordinary filling is a separate target.
-/
import FH.Proof_Net
import FH.R6_Pref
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

theorem zo_zero (P : Params) (g : ℝ) (Q : Box) (l : Record) (ext : FHG.ExtM) :
    FHG.Zo P g 0 0 ext Q l = Zcirc P g 0 0 Q l := by
  have h : FHG.PhiOnM 0 Q ext [] = 0 := by
    cases ext <;> funext h <;> simp [FHG.PhiOnM]
  simp only [FHG.Zo,FHG.ZoF,h,FHG.kernelF,Zcirc,kernel,mul_one]

theorem pot_zero_int (M : PM) (X : Finset M.Cell) (G : ML M) (μ : Measure M.Hist) :
    (∫⁻ ω, er (Real.exp (((Pot.zero M).on X 0 ω G).re)) ∂μ) = μ Set.univ := by
  have hz (ω) : (Pot.zero M).on X 0 ω G = 0 := by
    haveI : IsEmpty (Pot.zero M).ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  simp [hz,er]

variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m Clow : ℝ}
         {rk : FHG.RankRule} {Ccl ccl : ℝ}

theorem lc2_zero
    (h : LC2 rk (FH.P.modelP D (FH.R6.prefB D b cst)) F q μ m 0 g Ccl ccl Clow)
    (hc : Q.IsCube) (hl : q.R₀ ≤ Q.s) (hu : Q.s ≤ 2 * q.R₀)
    (ha : adC (Pm' D F q μ m) g Q e) :
    er (Real.exp (-(Clow * Q.s ^ 3))) * er g ^ (netCount Q (rcB Q e)).natAbs ≤
      Zcirc (Pm' D F q μ m) g 0 0 Q (rcB Q e) := by
  have hz : (FH.P.modelP D (FH.R6.prefB D b cst)).pref F q μ 0 FHG.Fld.zero g = 0 := by
    funext X w mk
    exact FH.R6.prefB_zero .. 
  have h₁ := (h Q (rcB Q e) .open_ hc (by simpa [FHG.Rj] using hl)
    (by simpa [FHG.Rj] using hu) ha.2.2 (rcB_half Q e) trivial).2
  rw [hz,zo_zero] at h₁
  exact h₁

/-- The exact price is recovered even at Clow, before the extra 1. -/
theorem c13_zero_of_mass
    (h : LC2 rk (FH.P.modelP D (FH.R6.prefB D b cst)) F q μ m 0 g Ccl ccl Clow)
    (hg : 0 ≤ g) (hl : q.R₀ ≤ V.1.s) (hu : V.1.s ≤ 2 * q.R₀)
    (ha : adC (Pm' D F q μ m) g V.1 e)
    (hmass : Zcirc (Pm' D F q μ m) g 0 0 V.1 (rcB V.1 e) ≤
             kerC (Pm' D F q μ m) g V.1 ∅ e Set.univ) :
    er (Real.exp (-(Clow * V.1.s ^ 3))) ≤ gPow g (netCount V.1 (rcB V.1 e)) *
      (∫⁻ ω, er (Real.exp (((FH.R6.stB D b cst F q μ m d J hor g 0).1.on
        (cls' V.1) 0 ω ∅).re)) ∂kerC (Pm' D F q μ m) g V.1 ∅ e) := by
  simp only [FH.R6.stB,stage]
  apply restore_net ha hg
  exact le_trans ((lc2_zero h V.2.1 hl hu ha).trans hmass)
    (pot_zero_int (pmC d J (Pm' D F q μ m) hor) (cls' V.1) ∅
      (kerC (Pm' D F q μ m) g V.1 ∅ e)).symm.le

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.zo_zero
#print axioms FH.RiskH.Bridge.pot_zero_int
#print axioms FH.RiskH.Bridge.lc2_zero
#print axioms FH.RiskH.Bridge.c13_zero_of_mass
