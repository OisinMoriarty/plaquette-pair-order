/-
Toll: the ONE open proposition of the field lcb. NeedCompare is INPUT (S4, files Clip_ and Hull_).
FH/Toll_Final.lean derives SimplePath.TestBridge from it.

CompareAt s k: at a regular Fine exterior and a presented graph there are an ordinary exterior ξ, a
common constant C and an error A with
  energy_torus ≤ C + A + countE G / 2 + ordinary      at Fine marked fillings   (Above, constant C+A)
  C + ordinary ≤ energy_torus                         at Fine unmarked fillings (Below, constant C)
  A ≤ countE G / 20 + (2/5) total ρ.
A = 0 is allowed. G ≠ ∅ or n > 0 is given. Only Good at j < k and LC at j ≤ k are premises, so the
induction in NP.Rim.stages is not circular. The facts 3000 ≤ R₀, Axis.Ready, Inv and Clip.NeedShift
are premises; Toll_Final puts their thresholds into t.
-/
import FH.Toll_Interface
import FH.Clip_Ready
import FH.Clip_NP_Rim_Bridge
import FH.TT_Data
open MeasureTheory FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.HI FH.RiskH.NP.General Classical
open FH.RiskH.Marked (countE Presents)
open FH.RiskH.Tests (Input Scales Supported total)
open FHG (Fix3 Par Thr V3)
open FHGR.U (Adm3)

def CompareAt (s : Data) (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    ∀ (V : CbB d J) (e : ExB d J) (G : Finset (MkB d J)) (n : ℕ) (x : Fin n → V3) (ρ : Fin n → ℝ),
      Input s k hor V e G x ρ → NP.Pure.Ready s.g V e → G ≠ ∅ ∨ 0 < n →
      ∀ Γ : FHG.Graph, Presents V G Γ → Supported G Γ →
        ∃ (ξ : FHG.ExtM) (C A : ℝ), A ≤ countE G / 20 + (2/5) * total ρ ∧
          FHGR.U.ExtOk ξ V.1 (rcB V.1 e) ∧
          Above s k hor V G e Γ ξ (C + A) ∧ Below s k hor V e ξ C

/-- Structural facts at the data, all consequences of the threshold. -/
structure Facts (s : Data) : Prop where
  valid : s.Valid
  scales : Scales s
  half : s.c.ccl ≤ 1/2
  big : 3000 ≤ s.q.R₀
  axis : Axis.Ready s.b s.cst s.F s.q s.μ s.m
  inv : ∀ (k d J : ℕ) [NeZero d] [NeZero J], s.Period k d J → FH.TT.Inv s k d J true
  shift : Clip.NeedShift s
  g1 : s.g ≤ 1

/-- INPUT. -/
def NeedCompare [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) : Prop :=
  ∃ (N : ℕ) (t : Fix3 → Thr), ∀ A > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ μ m S g, 1 ≤ S → FHG.InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m →
    let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
    Facts s → ∀ k : ℕ, N < k → 684 < k → s.q.R₀ ^ 58 < s.R k →
      (∀ j ≤ k, s.LC j) → (∀ j < k, General.Good s j) → CompareAt s k

end FH.RiskH.NP.Toll
