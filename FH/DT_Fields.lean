/-
Sufficient pressure hypotheses for D.9 on sparse fixed probes and prescribed checkerboards. No exponential estimate on nonlinear currents or tile moments is assumed here.
-/
import FH.DT_ClassField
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

def FieldLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C K : ℝ, ∃ ρ > 0, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ (m : ℕ) [NeZero m], m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ t ∈ Set.Ico 0 (Net.dt m (Net.binsT m)),
      Net.Piecewise S.P (Ψ S) m C K t ∧ Net.Columns S.P (Ψ S) m C ρ t

theorem box_of_fields (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hz : FieldLaw A G14 P₀ c (tor Φp)) : BoxLaw A G14 P₀ c (tor Φp) := by
  obtain ⟨C,K,ρ,hρ,M,z⟩ := hz
  obtain ⟨Cpx,m₀,p⟩ := pf
  let r := 1/(4*(|K|+1))
  have hr : 0 < r := by unfold r; positivity
  have u : 2*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg K]
  have hK : 4*K*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [le_abs_self K]
  let E := max (max (2000/r) (C+16*r+64+30+25)) (max (200/ρ) (C+16+20))
  have v : max (max (2000/r) (C+16*r+64+30+25)) (max (200/ρ) (C+16+20)) ≤ E := le_rfl
  simp only [max_le_iff] at v
  refine ⟨E,lt_of_lt_of_le (by positivity) v.1.1,max M m₀,?_⟩
  intro S D hs pr t m _ h hd hl a ha
  obtain ⟨hM,h₀⟩ := max_le_iff.1 h
  have ms : MeasT (tor Φp S) m := tor_meas (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  obtain ⟨x,y⟩ := z S D hs pr t m hM hd hl a ha
  exact ⟨x.energy hs.exp.σpos ms hr u hK v.1.1 v.1.2, y.check hs.exp.σpos ms hρ v.2.1 v.2.2⟩

theorem d9_by_fields (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : FieldLaw A G14 P₀ c (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_by_packed hk pf ho hμ hA hsup pu (box_of_fields pf ho hz)

end FH.DT
#print axioms FH.DT.box_of_fields
#print axioms FH.DT.d9_by_fields



