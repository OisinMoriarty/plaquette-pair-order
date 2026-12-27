/-
The outer test law only needs the actual readings of the exterior. The generated
prefix still uses full previous-stage agreement off countably many clocks.
-/
import FH.Clip_NP_Port_Pair
import FH.Clip_NP_Glass_Change
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Port
open FH.RiskH.Port
open Lens General FH.RiskH.Lens FH.RiskH.General
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

open General Filter Topology
variable {a : Ret g d J} {b : ℕ → Ret g d J} {Y : ℕ → Set ℝ}
variable (P) (g) (hl : Q.len < J)
  (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d:=d) (J:=J) Q ⊆ X)
  (H : Approx X Y a b) (he : ∀ᶠ n in atTop, Ends Q a.1 (b n).1) (G₁ : Finset (MkB d J))
include hl hG hX H he


theorem refined (η : Ret g d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Refine Q X Y (draw Q G (extC Q a.1.1 G₁) η z)
        (fun n => draw Q G (extC Q (b n).1.1 G₁) η z) := by
  have aux : ∀ n, ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Ends Q a.1 (b n).1 → Compare X (Y n) a.1 (b n).1 →
      Both Q X (Y n) (draw Q G (extC Q a.1.1 G₁) η z).1
        (draw Q G (extC Q (b n).1.1 G₁) η z).1 := by
    intro n
    by_cases c : Ends Q a.1 (b n).1
    · by_cases h : Compare X (Y n) a.1 (b n).1
      · exact (draws (a:=a) (a':=b n) P g hl hG hX h c G₁ G₁ η η).mono fun _ e _ _ => e
      · exact Filter.Eventually.of_forall fun _ _ e => (h e).elim
    · exact Filter.Eventually.of_forall fun _ e => (c e).elim
  refine (ae_all_iff.mpr aux).mono fun z hz => ?_
  exact (he.and H).mono fun n p => hz n p.1 p.2

theorem exchange (F : Ret g d J → ℝ≥0∞)
    (hf : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ x, F x ≤ C)
    (conv : ∀ w v, Refine Q X Y w v →
      Tendsto (fun n => F (v n)) atTop (𝓝 (F w)))
    [IsFiniteMeasure (cond P g Q G G₁ a)] :
    Tendsto (fun n => ∫⁻ z, F z ∂cond P g Q G G₁ (b n)) atTop
      (𝓝 (∫⁻ z, F z ∂cond P g Q G G₁ a)) := by
  let D := μ P g Q G (extC Q a.1.1 G₁)
  let f (x : Ret g d J) := draw Q G (extC Q x.1.1 G₁) a
  have mf (x) : Measurable (f x) := draw_m _ _ _ _
  have e0 : D.map (f a) = cond P g Q G G₁ a :=
    map_draw Q G a (Rok_ext Q a.1 G₁) (Fine.ext a.2 Q G₁)
  have e1 : ∀ᶠ n in atTop, D.map (f (b n)) = cond P g Q G G₁ (b n) :=
    (he.and H).mono fun n hn =>
      redraw (a:=a) (a':=b n) P g hl hG hX hn.2 hn.1 G₁ G₁ a
  haveI : IsFiniteMeasure D := by
    constructor
    have h' : cond P g Q G G₁ a Set.univ < ⊤ := measure_lt_top _ _
    rw [← e0,Measure.map_apply (mf a) MeasurableSet.univ,Set.preimage_univ] at h'
    exact h'
  have me (x) : Measurable fun z => F (f x z) := hf.comp (mf x)
  have lim : Tendsto (fun n => ∫⁻ z, F (f (b n) z) ∂D) atTop (𝓝 (∫⁻ z, F (f a z) ∂D)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
      (fun _ => me _) (fun _ =>
      Filter.Eventually.of_forall fun _ => h _) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top hC (measure_ne_top _ _)
    exact (refined P g hl hG hX H he G₁ a).mono fun z hz => conv _ _ hz
  rw [← e0,lintegral_map hf (mf _)]
  refine lim.congr' (e1.mono ?_)
  intro n en
  dsimp only
  rw [← en,lintegral_map hf (mf _)]

end FH.RiskH.NP.Port
#print axioms FH.RiskH.NP.Port.exchange
