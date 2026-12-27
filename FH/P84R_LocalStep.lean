/-
The field rules from the cut step and the single-slab facts at terminal states.
-/
import FH.P84R_Cover
import FH.P84R_Open
import FH.P84T_Marks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref InI Sub)
open FHGR.U FHGR.U.W
open FH.T (pull)
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

omit [Item3] in
theorem pref_loose (F : Fix3) (q : Par) (μ : ℝ) (L : ℕ) : P84T.Loose (Pref M₀ F q μ L) :=
  P84T.model_loose _ _ _

/-- Open statement two after the opening of the time circle: single slabs only.
The offset may be any one which avoids the node times. Graphs with a source are
excluded: at rate zero their walls have no weight, while the opened slab has. -/
def LocalStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    ∀ a : Stage (actual M F { q with ε := ε } μ m b L J), a.state.Terminal → 1 ≤ a.f →
    (∀ v, (a.G.node v).src = 0) → ∀ p : Pick (prm M F { q with ε := ε } μ m) L J (FHGR.ellOf b L)
        (radius b L F.X.P₀.K) a.R,
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Safe a.G δ ∧ ∃ (G : FHG.Graph)
        (τ : ℕ → PA.KT L → List Timed → ℝ≥0∞), a.Local p δ C G τ

theorem cores_of_local (h : LocalStep M₀) : CoreStep M₀ := by
  intro F hF hτ s₀
  obtain ⟨t,h⟩ := h F hF hτ s₀
  refine ⟨t,fun b hb bp q c hc => ?_⟩
  obtain ⟨C,c0,L0,h⟩ := h b hb bp q c hc
  refine ⟨C+18,by linarith,L0,fun ε hε μ m L J hL hA a ht n p => ?_⟩
  by_cases src : ∀ v, (a.G.node v).src = 0
  swap
  · push_neg at src
    obtain ⟨v,hv⟩ := src
    exact ⟨1/2,by norm_num,by norm_num,_,_,a.source_cores p _ hv⟩
  obtain ⟨δ,d,e,sf,G,τ,k⟩ := h ε hε μ m L J hL hA a ht n src p
  exact ⟨δ,d,e,G,_,k.cores c0 ht hA.pot (pref_loose F _ μ L) hA.even d e sf⟩

theorem rules_of_local (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (pull rank) M₀) (hs : PrefS M₀) (cut : CutStep M₀) (loc : LocalStep M₀) :
    FH.O87.StateRules (pull (FH.W.rkF (K.rkK b₀))) M₀ :=
  rules_of_cores hD hp hc hs cut (cores_of_local loc)

#print axioms cores_of_local
#print axioms rules_of_local
end FH.P84R
