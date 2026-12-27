import FH.G22_Estimate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem Sharp.functional (h : Sharp rk Y cs ws es n U Z q B) (hq : QOk q cq Cq)
    (l : Tendsto (G22.dues Y cs ws) (U : Filter Trial) (𝓝 D)) :
    FHE.V16.Functional q (B-D) (limit cs ws U) := by
  refine ⟨h.linear,?_⟩
  intro b a
  have e (ε : ℝ) (p : 0 < ε) :
      D + limit cs ws U b ≤ B + (∫ x in FHE.Q, q (b x)) + (4+6*Z)*ε := by
    apply le_of_tendsto ((h.approach a).const_add D)
    apply Eventually.filter_mono toward
    filter_upwards [h.estimate hq a p] with j u
    exact le_of_tendsto (l.add (h.tend a j)) u
  by_contra! z
  have p := h.data.pos
  let r := limit cs ws U b - (B-D + ∫ x in FHE.Q, q (b x))
  have g : 0 < r := sub_pos.mpr z
  have k : 0 < 4+6*Z := by positivity
  have u := e (r/2/(4+6*Z)) (by positivity)
  rw [mul_div_cancel₀ _ k.ne'] at u
  unfold r at u
  linarith only [z,u]

theorem Sharp.limit_dues (h : Sharp rk Y cs ws es n U Z q B) (hq : QOk q cq Cq)
    (p : ∀ᶠ v in (U : Filter Trial), 0 ≤ G22.dues Y cs ws v) :
    Tendsto (G22.dues Y cs ws) (U : Filter Trial) (𝓝 (uv U (G22.dues Y cs ws))) := by
  exact uv_t (K:=B+1+3*Z) ((p.and (h.dues hq)).mono fun _ g =>
    (abs_of_nonneg g.1).trans_le g.2)

#print axioms Sharp.functional
end FH.G22
