/-
FH.Sc7_Bare. The screened zero-potential lower bound at the actual activity, with no dependence on the graph or the local marker list.
-/
import FH.Tm7_Base
import FH.U_T1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.U FH.HX.Sh
variable {P : Params} {Q : Box} {lam : Record} {g : ℝ}
  {H : ℝ≥0∞} {X : Fixd} {e : FHG.ExtM}

theorem floor0 [FHGR.U.Item3] (hx : FixOk X) (big : 8192 ≤ (X.P₀.B:ℝ))
    (h12 : FH.U.X.Need_B_12 X) :
    ∀ᶠ D : ℝ in atTop, ∀ (P : Params) (Q : Box) (lam : Record) (H : ℝ≥0∞) (e : FHG.ExtM),
    SameP X.P₀ P → 0 ≤ P.ε₀ → P.ε₀ ≤ 1 → |P.μ| ≤ X.Cst * P.ε₀ →
    Q.IsCube → Q.s = D → H ≠ 0 → Screened P H D → FHG.Adm P H Q lam →
    FHGR.U.ExtOk e Q lam → E (-(30 * D^3)) ≤ Tm7.bare P (gOf H) Q lam := by
  obtain ⟨C,_,d,h⟩ := h12
  filter_upwards [band hx C,eventually_ge_atTop d,eventually_ge_atTop (4*W8.tol X.P₀.B)]
    with D pay hd ht P Q lam H e same a b m hc hq hH scr adm ext
  subst D
  have bs := same.2.2.2.2.2.2.2.2.1
  obtain ⟨ins,_⟩ := S8.inset (P:=P) hc (by rw [bs];exact big) (by rw [bs];exact ht)
  have pot : U.PotOkM P.ε₀ (fun _ _ _ => 0) := T.U.potOk_iff.1 (Tm7.zero_ok a b)
  obtain ⟨⟨wf,nil,h1,h2,h3,h4,_⟩,near⟩ := adm
  have low := vacuum_lower (P:=P) a b pot ins.szw (gOf H)
  have z := h P _ Q H H lam (T.tX e) vacuum vacuum same a b m pot hc hd hH scr le_rfl
    ⟨wf,nil,near⟩ ⟨h1,h2,h3,h4⟩ (T.U.extOk_iff.mp ext) (evenVac _ _) (evenVac _ _) _ low
  have l := of_lower z
  have zz : FHG.PhiOnM (fun _ _ _ => 0) Q e [] = 0 := by
    funext x;cases e <;> simp [FHG.PhiOnM]
  rw [Zo,T.zoF_eq,FHG.ZoF,zz] at l
  exact (E_le (by linarith only [pay P H same scr])).trans l

#print axioms floor0
end FH.Sc7
