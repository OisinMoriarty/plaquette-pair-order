/-
Exact stage-zero C13. The lower comparison preserves Clow before any enlargement.
-/
import FH.Proof_Mass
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

/-- The C13 field of LCrS, without any change of domain or price. -/
def C13At {M : PM} (g R Clow : ℝ) (U : Pot M) : Prop :=
  ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2*R → M.adm g Q e → M.plain Q e →
    (g = 0 → M.net Q e = 0) ∧ (Realized M Q e →
      er (Real.exp (-(Clow * M.side Q ^ 3))) ≤ gPow g (M.net Q e) *
        ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e)

theorem C13At.mono {M : PM} {U : Pot M} {R A B : ℝ} (h : C13At g R A U) (hle : A ≤ B) :
    C13At g R B U := by
  intro Q e hlo hhi ha hp
  obtain ⟨hnet,hb⟩ := h Q e hlo hhi ha hp
  refine ⟨hnet,fun hr => le_trans ?_ (hb hr)⟩
  have h0 : 0 ≤ M.side Q := by linarith
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hle (by positivity))))

variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m Clow : ℝ}
         {rk : FHG.RankRule} {Ccl ccl : ℝ}

theorem c13_zero_exact
    (h : LC2 rk (FH.P.modelP D (FH.R6.prefB D b cst)) F q μ m 0 g Ccl ccl Clow)
    (hg : 0 ≤ g) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) :
    C13At g ((cq cst F q).Rj q.R₀ 0) Clow (FH.R6.stB D b cst F q μ m d J hor g 0).1 := by
  intro V e hlo hhi ha _
  change CbB d J at V
  change ExB d J at e
  change adC (Pm' D F q μ m) g V.1 e at ha
  have hl : q.R₀ ≤ V.1.s := by
    change (cq cst F q).Rj q.R₀ 0 ≤ V.1.s at hlo
    simpa [Cst.Rj] using hlo
  have hu : V.1.s ≤ 2 * q.R₀ := by
    change V.1.s ≤ 2 * (cq cst F q).Rj q.R₀ 0 at hhi
    simpa [Cst.Rj] using hhi
  exact ⟨adm_net ha,fun hr => c13_zero_of_mass (V:=V) (hor:=hor) h hg hl hu ha
    (unmarked_mass (V:=V) (hor:=hor) ha hr).le⟩

theorem c13_zero
    (h : LC2 rk (FH.P.modelP D (FH.R6.prefB D b cst)) F q μ m 0 g Ccl ccl Clow)
    (hg : 0 ≤ g) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) :
    C13At g ((cq cst F q).Rj q.R₀ 0) (Clow + 1) (FH.R6.stB D b cst F q μ m d J hor g 0).1 :=
  (c13_zero_exact h hg d J hor).mono (by linarith)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.c13_zero_exact
#print axioms FH.RiskH.Bridge.c13_zero
