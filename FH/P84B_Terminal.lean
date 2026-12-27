/-
The terminal cut in the form needed by the induction, with the numbers of the
record. `TerminalOn` is `Final` of P84T_All: the torus d x d x J is fixed and
no flag is left. The cut itself is `P84T.Arena.final_cut`; here its hypotheses
are discharged with the quantifiers of the field. The last theorem gives the
field `top` with C.10 taken from the field `lcb` of the same record.
-/
import FH.P84T_Top
import FH.R9_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical P84T FH.HI FH.PA FH.P FH.R6 FH.T.U
open FHG (Fld Fix3 Par Thr Model prm Jd TorOk InI)
open FHGR (Hof)
open FHGR.U (Adm3 Loc7)
open FHGR.U.W (C10T TopStepS)

variable {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr}
local notation "M₀" => modelP D (prefB D b cst)

abbrev TerminalOn [FHGR.U.Item3] := @Arena.Final

/-- The terminal cut at the side 3 D_f/2 for the actual model. The short tori
d < 12 D_f are the other branch, `P84T.short_actual`. -/
theorem terminal_on [FHGR.U.Item3] (hD : D.Good) (hc : CstB6 Cf D cst t1) (cy : C10T rank M₀)
    {F : Fix3} (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) (s₀ Clow C' : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ) (g : ℝ) (y : Fld),
      d0 ≤ d → TorOk F d J → InI M₀ F q d μ → FHG.Sub M₀ q.ε μ m → FHGR.G11 F d g →
      y.nm ≤ Cy*(d:ℝ)^(-F.γ) → Prior rank M₀ F q μ m g Clow d → 12*q.Df ≤ d →
      (∀ u, s₀ ≤ u → u ≤ (d:ℝ)/2 → Loc7 rank M₀ F q Clow C' μ m (Jd F q d) y g u) →
      ∀ ε Cs C4 rm, 0 ≤ ε →
        TerminalOn M₀ F q μ m g (Jd F q d) y d J ε Cs C4 rm (3/2*q.Df) ((d:ℝ)/8) := by
  obtain ⟨t,st⟩ := stage hD hc cy hF hτ Clow
  have σ1 : 7*F.X.P₀.σ < 1 := by
    obtain ⟨a,b,_,_,c,_⟩ := hF.x.g11
    linarith [hF.x.g12.2.2]
  obtain ⟨u,cr⟩ := eventually_atTop.1 (crude_late σ1 hF.x.g11.1 C')
  refine ⟨t.sup ⟨max u s₀,fun _ _ _ _ => 0,1,one_pos⟩,fun Cy hy => ?_⟩
  obtain ⟨d0,st⟩ := st Cy hy
  refine ⟨d0,fun q hq μ m d J g y hd ht hi hs hg hY hl big loc ε Cs C4 rm e0 => ?_⟩
  have S := st q hq.left μ m d J g y hd ht hi hs hg hY hl
  obtain ⟨v,w⟩ := max_le_iff.mp hq.right.Df.1
  have z := cr q.Df v
  have o := hq.Df.2
  exact Arena.final_cut rfl (loc _ (by linarith) (by linarith)) ⟨z.low,z.rate,z.pay⟩
    (by linarith) hq.Λ S.range.μ S.range.ν S.range.field e0 S.ready.pin S.range.high

/-- The field `top`, with C.10 supplied by the other fields of the record. -/
theorem top_of_lcb : ∃ C₀ : ℝ → ℝ, ∀ {T : FH.R5.Tl}, T.Ok → ∀ {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    @CstB6 (FH.R5.item3 T) Cf D cst t → @FH.CN.CstLC (FH.R5.item3 T) D cst t →
    (∃ t, @FH.CN.C12Bridge (FH.R5.item3 T) D b cst
      (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    @TopStepS (FH.R5.item3 T) (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀)))
      (modelP D (prefB D b cst)) := by
  obtain ⟨C,hC⟩ := FH.CN.c10_CN
  refine ⟨fun x => max (C x) (FH.R6.CN.C40 x),fun {T} hT {Cf} le {D} hD {b cst t} h₁ h₂ l => ?_⟩
  letI := FH.R5.item3 T
  have a : CstB6 C D cst t := FH.HY.CstB6.mono h₁ fun x => (le_max_left _ _).trans (le x)
  have c : CstB6 FH.R6.CN.C40 D cst t :=
    FH.HY.CstB6.mono h₁ fun x => (le_max_right _ _).trans (le x)
  obtain ⟨t₃,h₃⟩ := FH.CT.cht hD b cst
  obtain ⟨t₄,h₄⟩ := (FH.CN.lcb_iff_c12 hD c h₃).mpr l
  exact P84T.top hT hD h₁ (hC hD a h₂ h₃ h₄)

end P84B
#print axioms P84B.terminal_on
#print axioms P84B.top_of_lcb
