/-
Dominated convergence for the *original* conditional model on retained
histories, when the sets of tested letter clocks increase in the sense
of eventual membership. No normalization or ratio assumption here.
-/
import FH.Clip_NP_Lens_Draw
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

open FH.RiskH.NP.General FH.RiskH.General Filter Topology
variable {a : Ret g d J} {b : ℕ → Ret g d J} {Y : ℕ → Set ℝ}

def Tail (Y : ℕ → Set ℝ) : Set ℝ := {t | ∀ᶠ n in atTop, t ∈ Y n}

def Approx (X : Finset (RC d J)) (Y : ℕ → Set ℝ) (a : Ret g d J) (b : ℕ → Ret g d J) :=
  ∀ᶠ n in atTop, Compare X (Y n) a.1 (b n).1

def Refine (Q : Box) (X : Finset (RC d J)) (Y : ℕ → Set ℝ) (a : Ret g d J)
    (b : ℕ → Ret g d J) :=
  ∀ᶠ n in atTop, Both Q X (Y n) a.1 (b n).1

omit [NeZero J] in
theorem later (h : Clear J Q (Tail Y)) :
    ∀ᶠ n in atTop, Clear J Q (Y n) :=
  (Filter.Eventually.and h.1.2 h.2.2).mono fun _ p => ⟨⟨h.1.1,p.1⟩,h.2.1,p.2⟩

theorem Approx.mono {X' : Finset (RC d J)} (h : Approx X Y a b) (s : X' ⊆ X) :
    Approx X' Y a b := Filter.Eventually.mono h fun _ k => k.mono s (Set.Subset.refl _)

abbrev cond (P : Params) (g : ℝ) (Q : Box) (G G₁ : Finset (MkB d J)) (a : Ret g d J) :=
  (kerC P g Q G (extC Q a.1.1 G₁)).comap (Subtype.val : Ret g d J → HB d J)

variable (P) (g) (hl : Q.len < J) (hQ : Clear J Q (Tail Y))
  (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d:=d) (J:=J) Q ⊆ X)
  (H : Approx X Y a b) (G₁ : Finset (MkB d J))
include hl hQ hG hX H

theorem refined (η : Ret g d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Refine Q X Y (draw Q G (extC Q a.1.1 G₁) η z)
        (fun n => draw Q G (extC Q (b n).1.1 G₁) η z) := by
  have aux : ∀ n, ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Clear J Q (Y n) → Compare X (Y n) a.1 (b n).1 →
      Both Q X (Y n) (draw Q G (extC Q a.1.1 G₁) η z).1
        (draw Q G (extC Q (b n).1.1 G₁) η z).1 := by
    intro n
    by_cases c : Clear J Q (Y n)
    · by_cases h : Compare X (Y n) a.1 (b n).1
      · exact (draws (a:=a) (a':=b n) P g hl c hG hX h G₁ G₁ η η).mono fun _ e _ _ => e
      · exact Filter.Eventually.of_forall fun _ _ e => (h e).elim
    · exact Filter.Eventually.of_forall fun _ e => (c e).elim
  refine (ae_all_iff.mpr aux).mono fun z hz => ?_
  exact ((later hQ).and H).mono fun n p => hz n p.1 p.2

theorem change (F : Ret g d J → ℂ)
    (hf : Measurable F) {C : ℝ} (h : ∀ x, ‖F x‖ ≤ C)
    (conv : ∀ w v, Refine Q X Y w v →
      Tendsto (fun n => F (v n)) atTop (𝓝 (F w)))
    [IsFiniteMeasure (cond P g Q G G₁ a)] :
    Tendsto (fun n => ∫ z, F z ∂cond P g Q G G₁ (b n)) atTop
      (𝓝 (∫ z, F z ∂cond P g Q G G₁ a)) := by
  let D := μ P g Q G (extC Q a.1.1 G₁)
  let f (x : Ret g d J) := draw Q G (extC Q x.1.1 G₁) a
  have mf (x) : Measurable (f x) := draw_m _ _ _ _
  have e0 : D.map (f a) = cond P g Q G G₁ a :=
    map_draw Q G a (Rok_ext Q a.1 G₁) (Fine.ext a.2 Q G₁)
  have e1 : ∀ᶠ n in atTop, D.map (f (b n)) = cond P g Q G G₁ (b n) :=
    ((later hQ).and H).mono fun n hn =>
      redraw (a:=a) (a':=b n) P g hl hn.1 hG hX hn.2 G₁ G₁ a
  haveI : IsFiniteMeasure D := by
    constructor
    have h' : cond P g Q G G₁ a Set.univ < ⊤ := measure_lt_top _ _
    rw [← e0,Measure.map_apply (mf a) MeasurableSet.univ,Set.preimage_univ] at h'
    exact h'
  have me (x) : Measurable fun z => F (f x z) := hf.comp (mf x)
  have lim : Tendsto (fun n => ∫ z, F (f (b n) z) ∂D) atTop (𝓝 (∫ z, F (f a z) ∂D)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (me _).aestronglyMeasurable) (integrable_const _) (fun n =>
      Filter.Eventually.of_forall fun _ => h _) ?_
    exact (refined P g hl hQ hG hX H G₁ a).mono fun z hz => conv _ _ hz
  rw [← e0,integral_map (mf _).aemeasurable hf.aestronglyMeasurable]
  refine lim.congr' (e1.mono ?_)
  intro n en
  dsimp only
  rw [← en,integral_map (mf _).aemeasurable hf.aestronglyMeasurable]

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.change
