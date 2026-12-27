/-
RQ_Exact. `C86Q.Final.NeedExactU` from ONE open premise, `NeedWinU`: for every cell k responses X with the operator identity for
the windows (`W13.L.Phys.JWin`) and `ExactBounds X M`, M before F. The clause `ratio` is proved (RQ_Ratio) and is handed to the
premise, since the responses are normalized by Zeff.
-/
import FH.RQ_Ratio
import FH.W13L_Use
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ
open Classical FH.PA FH.R6 FH.HI FH.AR FH.C FH.W13
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.C86Q.Wire (Call Zc le2)
open FH.C86Q.Final (ForAll NeedExact NeedExactU)
open FH.W14 (coupA)

/-- **INPUT** (operator side). The ratio of the partition functions is a premise, not a claim. -/
def NeedWin [FHGR.U.Item3] {D : Local} (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∃ M : ℝ, 2 ≤ M ∧
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr,
      ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
        ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
          (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
          0 < Zc b cst hor F { q with ε := ε } L μ m n →
          |pf (D.τ * (2*L*n)) (two (Hmu D L ε μ)) / Zc b cst hor F { q with ε := ε } L μ m n - 1| ≤ (Nn L ^ 40)⁻¹ →
          ∀ k < 2*L*n, ∃ X : FH.HR.D84P.Responses L,
            FH.W13.L.Phys.JWin b ε μ hor (Pm' D F { q with ε := ε } μ m) L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)
              (coupA b ε hor L (le2 h.four)) (le2 h.four) k X ∧ FH.HR.D84P.ExactBounds X M

def NeedWinU (hor : Bool) : Prop := ForAll fun I D hD cst => @NeedWin I D FH.RZ.RK (FH.RZ.bs hD) cst hor

theorem needExactU_of (hor : Bool) (H : NeedWinU hor) : NeedExactU hor := by
  obtain ⟨C1, H⟩ := H
  obtain ⟨C2, R⟩ := ratioU hor
  refine ⟨fun x => max (max (C1 x) (C2 x)) (CN.C40 x), fun T D hD cst S K ru => ?_⟩
  have H := H T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_left _ _)) K ru
  have R := R T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_left _ _)) K ru
  obtain ⟨t, h1, h2⟩ := (S.mono (Cf := CN.C40) fun _ => le_max_right _ _).cb
  letI := FH.R5.item3 T
  intro c₀ Cβ hc hcC A hA
  obtain ⟨M, M2, H⟩ := H c₀ Cβ hc hcC A hA
  refine ⟨M, M2, fun F hF hτ => ?_⟩
  obtain ⟨_, h4⟩ := K.lcb
  obtain ⟨Clow, hCl, hlc⟩ := K.lcin
  obtain ⟨ta, H⟩ := H F hF hτ
  obtain ⟨tb, R⟩ := R c₀ Cβ hc hcC A hA F hF hτ
  obtain ⟨tc, E⟩ := FH.W13.L.Phys.exact_call hD h1 h2 h4 K.topL Clow hCl hlc hor c₀ Cβ A F hF hτ
  refine ⟨(ta.sup tb).sup tc, fun q => ?_⟩
  obtain ⟨La, H⟩ := H q
  obtain ⟨Lb, R⟩ := R q
  obtain ⟨Lc, E⟩ := E q
  refine ⟨max (max La Lb) Lc, fun ε ok L _ hL μ m n _ h => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨z, r⟩ := R ε ok.left.right L hL.1.2 μ m n h
  have H := H ε ok.left.left L hL.1.1 μ m n h z r
  refine ⟨fun k hk => ?_, r⟩
  obtain ⟨X, j, e⟩ := H k hk
  exact ⟨X, E ε ok.right L hL.2 μ m n h _ _ k X j, e⟩
#print axioms needExactU_of
end FH.RQ
