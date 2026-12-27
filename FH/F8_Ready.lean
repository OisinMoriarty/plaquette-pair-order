/-
Preparation for both forms of F.4. The single assumption SPrAll at
the parent scale gives the needed smaller pressures and potential norms.
The comparison of prefixes comes from the zero-field B,C estimates.
-/
import FH.F8_Transfer
import FH.F8_Bare
import FH.F8_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG (Fix3 Par Thr Model InI Sub prm Pref)
open FHGR.U (Item3 SPrAll Adm3 SPr)
open FHGR.U.W
open FH.P
variable [Item3]

structure Ready (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (μ m R Cb C0 : ℝ) : Prop where
  bare : Bare (prm M F q μ m) Cb C0
  prev : ∀ s, 3/2*q.Df ≤ s → s ≤ R/2 →
    FHGR.U.AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s ∧
    FHGR.U.PotOkM q.ε₀ (Pref M F q μ s) ∧
    ∃ B, s^3 * B ≤ 1/100 ∧ IncL (Pref M F q μ R) (Pref M F q μ s) B

def Setup (rk : FHG.RankRule) (M : Model) : Prop :=
  ∃ Cb > 0, ∃ C0 > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ d : ℝ,
    ∀ q : Par, ∀ R μ m, SPrAll rk M F q t s₀ R → 1 ≤ R → InI M F q R μ → Sub M q.ε μ m →
      Ready rk M F q μ m R Cb C0 ∧ (d ≤ R → FHGR.U.PotOkM q.ε₀ (Pref M F q μ R))

theorem setup_model {D : FH.HI.Local} (hD : D.Good) {pref} {rk₀ : FH.B.RankRule}
    (bc : PartBC rk₀ (modelP D pref)) :
    Setup (FH.T.pull (FH.W.rkF rk₀)) (modelP D pref) := by
  have hM := modelP_Ok hD pref
  have pb := (modelP_cond hD pref (FH.HX.Pm.G_1_modelP hD pref) FH.HX.Pm.G_4_proof).1
  have l0 := field_lc0 bc pb
  obtain ⟨Cb,hb,C0,h0,H⟩ := bare_model hD pref
  refine ⟨Cb,hb,C0,h0,fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1,Ha⟩ := H F hF.ok hτ
  obtain ⟨t2,d,Hc⟩ := c11D_of hM l0 (field_c11 bc) F hF hτ s₀
  obtain ⟨t3,x,-,Ht⟩ := tail_inc l0 (field_c10z bc) (field_c11 bc) F hF hτ s₀
  refine ⟨(t1.sup t2).sup (t3.sup ⟨x,fun _ _ _ _ => 0,1,one_pos⟩),d,fun q R μ m h hR hi hs => ?_⟩
  have qo := h.1
  have ax : x ≤ q.Df := qo.right.right.Df.1
  have gap := hF.x.gap.1
  have gap' := hF.x.gap.2.trans (min_le_right _ _)
  have sm : (1 - F.X.cgap) * R ≤ R := by nlinarith
  have la : R/2 ≤ (1 - F.X.cgap)*R := by nlinarith
  have lr : FHGR.U.Loc (modelP D pref) F q (FH.T.pull (FH.W.rkF rk₀)) μ m ((1-F.X.cgap)*R) := by
    intro s a b
    have p : 0 < s := by linarith [qo.Df.2]
    exact h.2.1 s μ m a b (InI.mono hF.ok hM qo.e0.1 p (b.trans sm) hi) hs
  refine ⟨⟨Ha q qo.left.left R μ m hR hi hs, fun s a c => ?_⟩,
    fun hd => Hc q R hd ⟨qo.left.right,h.2⟩ μ m hi hs⟩
  have l := lr s a (c.trans la)
  exact ⟨l.asP,l.c11,Ht q R s μ m (by linarith [qo.Df.2]) (by linarith) hi hs
    ⟨qo.right.left,lr,h.2.2 R μ m hR hi hs⟩⟩

end FH.F8
#print axioms FH.F8.setup_model
