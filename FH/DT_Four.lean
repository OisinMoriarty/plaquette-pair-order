/-
D.9 for the genuine torus law now requires only the crowded-cell estimate and the three tile estimates.
-/
import FH.DT_GapD9
import FH.DT_Five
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
structure Moments4 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  crowd : ZperF P Φ m w (crowdX P m) ≤ er (C * (m : ℝ)^(2 * P.δ) * A') * Zper P Φ m w
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (bsL P r j)) ≤
      er (C * (1 + Real.log d)^2 * (d^(3*P.δ) * (r/d) * A' + d^(2+5*P.σ))) * Zper P Φ m w

/-- The crowding moment and the three tile estimates of D.9, on the placement lattices in O. -/
def D9Four (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → Moments4 S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}

theorem fill_gap {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m}
    {w : V3_D} {o : Site} {A' C : ℝ} (hδ : 0 ≤ P.δ) (ha : 1 ≤ A') (h : Moments4 P Φ m hm w o A' C)
    (n : ZperF P Φ m w (gapX P m) ≤ Zper P Φ m w) :
    Moments5 P Φ m hm w o A' (max C 1) := by
  have e := le_max_left C 1
  have f := le_max_right C 1
  have a0 := zero_le_one.trans ha
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨h.crowd.trans ?_,n.trans ?_,?_⟩
  · gcongr
  · refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le f (Real.one_le_rpow m1 (by positivity))) ha)
  intro j hj
  obtain ⟨t,b,s⟩ := h.tile j hj
  dsimp only [rj] at *
  refine ⟨t.trans ?_,b.trans ?_,s.trans ?_⟩ <;> gcongr

theorem d9_five_of_four (hk : 0 < P₀.K) (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (d9 : D9Four A G14 P₀ c O (tor Φp)) : D9Five A G14 P₀ c O (tor Φp) := by
  obtain ⟨_,m₀,pf⟩ := pf
  obtain ⟨C₁,d9⟩ := d9
  refine ⟨|C₁|,fun C₂ => ?_⟩
  obtain ⟨C,d₀,h⟩ := d9 C₂
  obtain ⟨d₁,g⟩ := Alter.gap_law (A := A) (Φp := Φp) hk c C₂
  refine ⟨max C 1,max d₀ (max m₀ d₁),fun S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok => ?_⟩
  obtain ⟨hb,hb',hb''⟩ := by simpa only [max_le_iff] using hb
  have p := (pf S D hs.toStateOk (ho S D hs t) m (by exact_mod_cast hb') hd hl).1.toPotOkM
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have sig := hs.exp.σpos
  have a : 1 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hm) (by positivity))) a1
  refine fill_gap (by unfold Params.δ; positivity) a
    (h S D hs pr t m hm hd hb hl w hw A' (le_trans ?_ a1) a2 low o ok)
    (g S D hs pr m hm hd hb'' p w hw A' a2 low)
  gcongr
  exact le_abs_self _

/-- Reduction of the D.9 input to just the four remaining estimates. -/
theorem d9_four (hk : 0 < P₀.K) (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (d9 : D9Four A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_five pf ho (d9_five_of_four hk pf ho d9)

end FH.DT
#print axioms FH.DT.d9_four
