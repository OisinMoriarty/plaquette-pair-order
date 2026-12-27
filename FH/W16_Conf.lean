/-
FH.W16_Conf. The path side of W14.Reduce.Stage0 cut into two statements. DEFINITIONS OF PROPOSITIONS ONLY, nothing is proved here.
`confJ ω`: the jet of ONE marked configuration (connected or not): its signed weight, and the integral over the ordinary histories
with its marks and the veto, with the probed factors of all events and vertices and the exposure of the whole density.
`ListsConf`: the sum over the lists at stage 0 is the integral of `confJ` over the valid configurations (jet form of
`PC.A10S_of` with `PE.C3S_of`; g = 0, zero source). `ConfWord`: that integral is the word expansion `pathW`.
-/
import FH.W16_Meet
open MeasureTheory FH.AR FH.HI FH.PA FH.PB FH.PD FH.C86Z FH.C86Z.Physical FH.W13 FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
/-- probed factors of the vertices of a configuration -/
def vertJ (ω : (Ysy b ε hor d).Ω) : Jet (Coord T (Pl d) E) :=
  ∏ k : Fin ω.1.1, eventJ (factor b ε hor d 0 (ω.1.2.1 k)) (τ (ω.2 k) (ω.1.2.1 k)) 0
/-- probed factor of the history: ordinary events, and the density with the failed labels of ω -/
def histJ (ω : (Ysy b ε hor d).Ω) (γ : HB d J) : Jet (Coord T (Pl d) E) :=
  pathJ 1 (fun t x => (((vl γ.1 x (u t)).n : ℝ) + C86B.failedQ b ε hor ω x (u t) : ℝ)) (fun _ => 1)
    (fun i : Fin γ.1.1.1 => match γ.1.1.2.2 i with
      | .inl a => ρ (γ.1.2 i) (.inl a)
      | .inr _ => 0) 0
def confJ (ω : (Ysy b ε hor d).Ω) : Jet (Coord T (Pl d) E) :=
  Jet.base (swF b ε P hor d J (turn 1) ω) * (vertJ b ε hor d τ ω *
    intJ (muB P J 0 (mkB b ε hor d J (ω, false))) fun γ => Jet.base (if veto b ε hor d J γ.1 ω then 1 else 0) * histJ b ε hor d J ρ u ω γ)
/-- every coefficient is integrable over the valid configurations -/
def ConfInt : Prop := ∀ s, IntegrableOn (fun ω => confJ b ε P hor d J ρ τ u ω s) {ω | Valid true ω} ((Ysy b ε hor d).ref J)
/-- INPUT -/
def ListsConf (c : Cst) (R₀ : ℝ) : Prop := ∀ hu : ∀ t, 0 ≤ u t ∧ u t ≤ J, ConfInt b ε P hor d J ρ τ u →
  Junction.allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 = intJ (((Ysy b ε hor d).ref J).restrict {ω | Valid true ω}) (confJ b ε P hor d J ρ τ u)
/-- INPUT -/
def ConfWord : Prop := (∀ t, 0 ≤ u t ∧ u t ≤ J) →
  ConfInt b ε P hor d J ρ τ u ∧ intJ (((Ysy b ε hor d).ref J).restrict {ω | Valid true ω}) (confJ b ε P hor d J ρ τ u) = pathW b ε P hor d J ρ τ u
end FH.W16
