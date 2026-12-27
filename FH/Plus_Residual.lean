/-
Isolating the C12 field. This is exactly the original LCbrS interface, dropping only C13.
-/
import FH.CN_OutB
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.CN
open FH.C FH.B FH.R6.CN
def C12At (M : PM) (ok : Finset M.Cell → ML M → Prop) (g R : ℝ) (U : Pot M) (r₀ K Ccl ccl : ℝ) : Prop := ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), ok (M.cells Q) G →
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) → MSep M G x r →
    ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.ker g Q G e ≤
      (∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e) * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)))

open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB 
open FHG hiding Fld C17

variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2)
def C12Bridge (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, C12At (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl

theorem LCbrS.c12 {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t : Fix3 → Thr}
    (h : LCbrS D b cst rk t) : C12Bridge D b cst rk t := by
  intro A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ hl k hk
  exact (h A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ hl k hk).C12

end FH.CN
#print axioms FH.CN.LCbrS.c12
