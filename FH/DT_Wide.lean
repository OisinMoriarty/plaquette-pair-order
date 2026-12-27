/-
D.9 via zero-tilt estimates only above a uniform width threshold.
-/
import FH.DT_TileGrow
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

open Squares

def Wide (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C > 0, ∃ R : ℝ, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ m (hm : 0 < m), m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ o, O o → ∀ j ≤ lastLevel S.P.B m, R < rj m j →
      Law0 S.P (Ψ S) m o C j (cutX m hm (trL S.P (rj m j) j)) ∧
      Law0 S.P (Ψ S) m o C j (cutX m hm (frozenL (rj m j) j))

theorem zero_of_wide
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hw : Wide A G14 P₀ c O (tor Φp)) : ZeroTiles A G14 P₀ c O (tor Φp) := by
  obtain ⟨C,hC,R,M,z⟩ := hw
  obtain ⟨N,hN⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  refine ⟨max C (coarse P₀ c R),lt_max_of_lt_left hC,max M (max N m₀),?_⟩
  intro S D hs pr t m hm hb hd hl o ok j hj
  obtain ⟨hM,hN',h₀⟩ := by simpa only [max_le_iff] using hb
  have a := hN m hN' S hs.toStateOk
  rcases le_or_gt (rj m j) R with hr|hr
  · obtain ⟨v,w⟩ := small_tests a hd hm hs pr
      (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM hj hr o
    have g : 0 < coarse P₀ c R := by unfold coarse; positivity
    exact ⟨v.lift a g (le_max_right _ _),w.lift a g (le_max_right _ _)⟩
  · obtain ⟨v,w⟩ := z S D hs pr t m hm hM hd hl o ok j hj hr
    exact ⟨v.lift a hC (le_max_left _ _),w.lift a hC (le_max_left _ _)⟩

theorem d9_by_wide (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hw : Wide A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_by_zero hk pf ho hμ hA hsup pu (zero_of_wide pf ho hw)

end FH.DT
#print axioms FH.DT.zero_of_wide
#print axioms FH.DT.d9_by_wide

