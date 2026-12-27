/-
V84Z_Orders. The third and fourth coefficient of the actual `effJ`, divided
by Z_per, as expectations under the law (H10): one square-type product and
the eleven joining terms in the order of J86D.Join.Parts.
Named hypotheses: EffInt; measurability of the scalar potential; for the
termwise split, integrability of each of the eleven terms.
-/
import FH.V84Z_Law
import FH.V84Z_Terms

open MeasureTheory FH.HI
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84Z
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {N : ℕ}

theorem fourth_law (hD : D.Good) (h₂ : 2 ≤ d) (hi : EffInt b ε P hor d J c R₀ r ρ τ N)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    {p : Fin 4 → Coord T (Pl d) E → ℂ} (hp : Shape p) (o1 o3 : ℂ) :
    let Φ := fun γ : HB d J => (potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅
    let Q := fun γ : HB d J =>
      pairS (p 0) (p 1) o1 (blk p (Φ γ) {0}) (blk p (Φ γ) {1}) (blk p (Φ γ) {0,1}) (dens d J r γ) (slope d J ρ γ) *
      pairS (p 2) (p 3) o3 (blk p (Φ γ) {2}) (blk p (Φ γ) {3}) (blk p (Φ γ) {2,3}) (dens d J r γ) (slope d J ρ γ)
    let I := fun k (γ : HB d J) => item p o1 o3 (dens d J r γ) (slope d J ρ γ) (Φ γ) k
    (∀ k, Integrable (I k) (law b ε P hor d J c R₀ N)) →
    con p ![0,o1,0,o3] (effJ b ε P hor d J c R₀ r ρ τ N) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, Q γ ∂law b ε P hor d J c R₀ N + ∑ k, ∫ γ, I k γ ∂law b ε P hor d J c R₀ N := by
  intro Φ Q I hI
  obtain ⟨h1, h2⟩ := con_law b ε P hor d J c R₀ r ρ τ hD h₂ N hi hZ hm p ![0,o1,0,o3]
  have e (γ : HB d J) : HY.p15 (off ![0,o1,0,o3] (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))) =
      Q γ + ∑ k, I k γ := fourth_terms hp (dens d J r γ) (slope d J ρ γ) (Φ γ) o1 o3
  simp only [e] at h1 h2
  have hs : Integrable (fun γ => ∑ k, I k γ) (law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun k _ => hI k
  have hq : Integrable Q (law b ε P hor d J c R₀ N) := by
    refine (h2.sub hs).congr (ae_of_all _ fun γ => ?_)
    exact add_sub_cancel_right (Q γ) (∑ k, I k γ)
  rw [h1, integral_add hq hs, integral_finset_sum _ fun k _ => hI k]

theorem third_law (hD : D.Good) (h₂ : 2 ≤ d) (hi : EffInt b ε P hor d J c R₀ r ρ τ N)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    {p : Fin 4 → Coord T (Pl d) E → ℂ} (hp : Shape p) (hz : p 2 = 0) (o1 o3 : ℂ) :
    con p ![0,o1,1,o3] (effJ b ε P hor d J c R₀ r ρ τ N) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, (let u := blk p ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅)
        let A := ∑ i, sl (p 0) (slope d J ρ γ i)
        let R := rd (p 1) (dens d J r γ) + u {1} + o1
        let R' := rd (p 3) (dens d J r γ) + u {3} + o3
        A * R * R' + u {0} * R * R' + (u {0,1} * R' + u {0,3} * R) + (A + u {0}) * u {1,3} + u {0,1,3})
        ∂law b ε P hor d J c R₀ N := by
  rw [(con_law b ε P hor d J c R₀ r ρ τ hD h₂ N hi hZ hm p ![0,o1,1,o3]).1]
  exact integral_congr_ae (ae_of_all _ fun γ =>
    third_terms hp (dens d J r γ) (slope d J ρ γ)
      ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) hz o1 o3)

end FH.V84Z
#print axioms FH.V84Z.fourth_law
#print axioms FH.V84Z.third_law
