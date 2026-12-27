/-
K8_Wire. Uses of `K8.ldom`.
`with_book`: one bound f with `LDom` and with (H8) as a `Book` (k = 10, i = 0), threshold before the volume, N and the
probes. `of_test`: the same for the constants `cq cst F q` and the parameters `Pm' D F q μ m`, from the restricted bridge
`TestBridge` (`Known.lcb` of FH/RZ_Close.lean); the threshold is a `Thr`. CONDITIONAL on that bridge.
-/
import FH.K8_Local
import FH.C86Q_Law
open MeasureTheory Filter FH.C FH.PA FH.PB FH.R6 FH.HI
open FH.CN (CstLC)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
set_option linter.unusedVariables false
noncomputable section
namespace FH.K8
open Classical FH.RiskH FH.RiskH.NP.Part RQ
open FH.B86T (Large jetC)
open FH.HR (dlt)

/-- a nonnegative f with `LDom`, whose book satisfies (H8) with power 10 -/
def Booked {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (B : ℝ) : Prop :=
  ∃ (f : (FH.W13.Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hf : ∀ a, 0 ≤ f a), FH.V84K.LDom b ε P hor d J c R₀ N B f ∧
    (FH.C86Q.book (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) f hf).H8 10
      (4 * 2^10 * dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10)

theorem with_book {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, EarlierT b ε P hor d J c R₀ A N → Booked b ε P hor d J c R₀ N B := by
  obtain ⟨R₁,h1,H⟩ := ldom hD c hc A B hA
  obtain ⟨R₂,h2⟩ := eventually_atTop.1 (FH.B86T.large (jetC c.Cv 10) (67+9+(10:ℕ)) hc.n.1)
  refine ⟨max R₁ R₂,h1.trans (le_max_left _ _),fun R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N he => ?_⟩
  obtain ⟨f,hf,h⟩ := H R₀ ((le_max_left _ _).trans hR) ε b P hor d J e0 hσ hd h4 N he
  exact ⟨f,hf,h,FH.C86Q.book_h8 f hf fun z S hS =>
    h.2 10 0 z S (h2 R₀ ((le_max_right _ _).trans hR)) fun a ha => ⟨Nat.zero_le _,hS a ha⟩⟩

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {F : Fix3} {Cl B : ℝ} {t1 t4 : Fix3 → Thr}

/-- the threshold of `with_book`, as a function of the constants -/
def thr8 (hD : D.Good) (A B : ℝ) (hA : 0 ≤ A) (c : Cst) : ℝ := if h : c.Ok then (with_book hD c h A B hA).choose else 0

/-- **local (H8) and its book for the actual parameters, from the restricted bridge** -/
theorem of_test (hD : D.Good) (h1 : CstB6 CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (h4 : NP.SimplePath.TestBridge D b cst rk t4) (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) (B : ℝ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d J : ℕ) [NeZero d] [NeZero J] (hor : Bool),
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m →
      Even d → 4 ≤ d → Even J →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ J) →
      (∀ i < N, CY.Assured rk (CY.source b cst) F q Cl μ m 0 i) →
      Booked b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ N B := by
  obtain ⟨t,ht⟩ := RQ.region_of_test hD h1 hLC h4 hCl hF hτ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,_,h1⟩ := h1 F hF hτ
  have hA : 0 ≤ Cl + 1 := by linarith
  refine ⟨(t.sup (t1 F)).sup ⟨0,fun a l r e => thr8 hD (Cl+1) B hA (cst F a l r e),1,zero_lt_one⟩,?_⟩
  intro q hq μ m S N d J _ _ hor hS hi hs ed d4 eJ hsize hl
  have hc : (cq cst F q).Ok := (h1 q hq.left.right).1.1.1
  have hR : thr8 hD (Cl+1) B hA (cq cst F q) ≤ q.R₀ := hq.right.R.2
  unfold thr8 at hR
  rw [dif_pos hc] at hR
  exact (with_book hD (cq cst F q) hc (Cl+1) B hA).choose_spec.2 q.R₀ hR q.ε b (Pm' D F q μ m) hor d J hq.right.e.1
    (FH.C86Q.sigma_fix hF.ok q μ m) ed d4 N (ht q hq.left.left μ m S N d J hor hS hi hs ed eJ hsize hl)
end FH.K8
#print axioms FH.K8.with_book
#print axioms FH.K8.of_test
