/-
The conditions for running the same-rate input theory on a common comparison torus.
-/
import FH.CY_Prepared
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

abbrev source {D₀ : Local} (b : SBas D₀) (cst : CstF) :=
  FH.P.modelP D₀ (R6.prefB D₀ b cst)

def Assured (rk : FHG.RankRule) (M : FHG.Model) (F : Fix3) (q : Par) (Cl μ m g : ℝ)
    (j : ℕ) : Prop := FHGR.U.LC rk M F q μ m j g (q.Λ+1) 1 Cl

structure Bridge (rk : FHG.RankRule) {D₀ : Local} (b : SBas D₀) (cst : CstF) (Cl : ℝ)
    (F : Fix3) (q : Par) : Prop where
  ready : Prepared (Cl+1) (cq cst F q) q.R₀
  radius : ∀ i, (cq cst F q).Rj q.R₀ i = FHG.Rj F q i
  cheap : ∀ μ m S, 1 ≤ S → InI (source b cst) F q S μ → FHG.Sub (source b cst) q.ε μ m →
    cC2 (Pm' D₀ F q μ m) ≤ (cq cst F q).Cn
  path : ∀ (μ m S : ℝ) (i : ℕ) g, 1 ≤ S → InI (source b cst) F q S μ →
    FHG.Sub (source b cst) q.ε μ m → 0 ≤ g → g ≤ 1 →
    (∀ j ≤ i, Assured rk (source b cst) F q Cl μ m g j) →
    ∀ n : ℕ, ∀ [NeZero n], Even n → 200 * FHG.Rj F q i ≤ n →
    ∀ f : FHG.Fld, ‖FH.W.cx f‖ ≤ (thin (cq cst F q) (Cl+1)).del q.R₀ (i+1) →
    let P := Pm' D₀ F q μ m
    let c := cq cst F q
    let F₀ := famC (F0B b q.ε P f.hor n n c.κ g)
    let s := R6.stB D₀ b cst F q μ m n n f.hor g i
    Single (model n n P f.hor) (envelope n) (mGB n n) KiB (Spn F₀) agB (thin c (Cl+1))
      R6.c5 q.R₀ i (FH.W.cx f) s.1 s.2

theorem exp_ok (h : Adm3 F) : FH.B.ExpOk F.X.P₀ := by
  have v := h.x.g11
  have g := h.x.g12.2.2
  have a := v.2.2.2.2.1
  have s := v.1
  refine ⟨s,by linarith,h.x.g12.1,by linarith [v.2.1],v.2.2.1,⟨by linarith,g⟩,
    by linarith [h.x.g4],by linarith [v.2.1]⟩

#print axioms exp_ok
end FH.CY
