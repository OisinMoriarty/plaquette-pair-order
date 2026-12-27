/-
D.9 for the unconditioned law in the D.13 chain. The checkerboard and trace estimates are both derived. The smallness threshold is chosen before the final torus scale.
-/
import FH.DT_ColumnLaw
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}


def D9Criterion (P₀ : Params) (cμ cp δ : ℝ) : Prop :=
  ∀ {A : PriorPreds} {G14 : State → ℕ → Prop} {c : DConst} {O : Site → Prop}
    {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
    {rk : RankRule} {X : Fixd} {Cp C₁ C₂ : ℝ}, c.cμ = cμ → 0 ≤ c.str → c.str ≤ 16 →
    FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂ → 0 < P₀.K → KQ.Pfx P₀ c Ok Φp →
    (∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D) →
    (∀ S s, A.P S s → MarkedP rk X Cp S s) →
    D9Price A G14 P₀ c cp → PerUnit A G14 P₀ c (tor Φp) → D9Tail A G14 P₀ c δ →
    D9 A G14 P₀ c O (tor Φp)

theorem d9_ready [FHGR.U.Item3] (P₀ : Params) {cμ cp : ℝ} (hμ : 0 ≤ cμ) (hcp : 0 ≤ cp) :
    ∃ δ > 0, D9Criterion P₀ cμ cp δ := by
  obtain ⟨δ,hδ,col⟩ := column_law P₀ hμ hcp
  refine ⟨δ,hδ,?_⟩
  intro A G14 c O Φp Ok rk X Cp C₁ C₂ eq h0 h16 p4 hK pf ho hA pr pu ta
  subst cμ
  have su := Partition.supplies h0 h16 hμ p4 pf ⟨cp,hcp,pr⟩ ho
  exact d9_by_pressure hK pf ho hμ hA ⟨cp,hcp,pr⟩ pu
    (pressure_of_columns (volume_law su) (col rfl su pr ta))

theorem d9 {δ cp : ℝ} (crit : D9Criterion P₀ c.cμ cp δ)
    {C₁ C₂ : ℝ} (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (pr : D9Price A G14 P₀ c cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (ta : D9Tail A G14 P₀ c δ) : D9 A G14 P₀ c O (tor Φp) :=
  crit rfl h0 h16 p4 hk pf ho hA pr pu ta

end FH.DT
#print axioms FH.DT.d9_ready
#print axioms FH.DT.d9

