/-
Reduction of D.9 to five moments, with the event-count moment supplied by the torus prefix.
-/
import FH.DT_Activity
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
structure Moments5 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  crowd : ZperF P Φ m w (crowdX P m) ≤ er (C * (m : ℝ)^(2 * P.δ) * A') * Zper P Φ m w
  gap : ZperF P Φ m w (gapX P m) ≤ er (C * (m : ℝ)^(2 * P.δ) * A') * Zper P Φ m w
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (bsL P r j)) ≤
      er (C * (1 + Real.log d)^2 * (d^(3*P.δ) * (r/d) * A' + d^(2+5*P.σ))) * Zper P Φ m w

/-- The crowding and cyclic gap moments and the three tile estimates of D.9, on the placement lattices in O. -/
def D9Five (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → Moments5 S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}

theorem fill_num {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m}
    {w : V3_D} {o : Site} {A' C C' : ℝ} (ha : 0 ≤ A') (h : Moments5 P Φ m hm w o A' C)
    (n : ZperF P Φ m w numX ≤ er (C' * (m : ℝ)^3) * Zper P Φ m w) :
    Moments P Φ m hm w o A' (max C C') := by
  have e := le_max_left C C'
  have f := le_max_right C C'
  refine ⟨n.trans ?_,h.crowd.trans ?_,h.gap.trans ?_,?_⟩
  · gcongr
  · gcongr
  · gcongr
  intro j hj
  obtain ⟨t,b,s⟩ := h.tile j hj
  dsimp only [rj] at *
  refine ⟨t.trans ?_,b.trans ?_,s.trans ?_⟩ <;> gcongr

theorem d9_five (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (d9 : D9Five A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) := by
  obtain ⟨_,m₀,pf⟩ := pf
  obtain ⟨C₁,d9⟩ := d9
  refine ⟨|C₁|,fun C₂ => ?_⟩
  obtain ⟨C,d₀,h⟩ := d9 C₂
  refine ⟨max C (lenC P₀ c C₂),max d₀ m₀,fun S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok => ?_⟩
  obtain ⟨hb,hb'⟩ := max_le_iff.1 hb
  have p := (pf S D hs.toStateOk (ho S D hs t) m (by exact_mod_cast hb') hd hl).1.toPotOkM
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine fill_num (le_trans (by positivity) a1)
    (h S D hs pr t m hm hd hb hl w hw A' (le_trans ?_ a1) a2 low o ok)
    (num_bound hd hm hw hs pr p a2 low)
  gcongr
  exact le_abs_self _

end FH.DT
#print axioms FH.DT.d9_five
