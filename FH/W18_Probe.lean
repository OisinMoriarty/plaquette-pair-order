/-
FH.W18_Probe. The statements `LcP`, `LokP` of `W14_Asm`: PROVED (`lcP`, `lokP`).
`lcP`: for EVERY strength lam and every slope, by equality at field 0 (`Zero.lc_same`).
-/
import FH.W18_Zero
import FH.CN_OutB
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.W18.Probe
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W14.Probe FH.W14.Twist FH.W14.Asm
open FH.RiskH.NP.Part (keep moves agrees fam)
open FH.RiskH.NP.General (chosen)
open FH.R6.CN (LCrS LokS)

section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E]
  (κ lam : ℝ) (u : S → ℝ) (ρ : ℝ → Ac d → E → ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E)

/-- the inner density at strength 0 -/
theorem wi_zero (Q : Box) (γ : HB d J) : wiP d J u ρ x lam Q 0 γ = 1 := by
  have h : ∀ s a, evw d ρ x lam 0 s a = 1 := fun s a => by cases a <;> simp only [evw, leg_zero, add_zero, ite_self]
  simp only [wiP, FH.W14.Probe.dens, leg_zero, h, Complex.exp_zero, ite_self, Finset.prod_const_one, mul_one]

/-- the start coefficient at strength 0 is the actual one at field 0 -/
theorem st_zero (Z : (init b ε P hor d J κ).ι) (γ G θ s) :
    stP P hor d J u x lam b ε κ τ Z γ G θ s 0 = ((init b ε P hor d J κ).lab Z).f γ G θ s 0 := by
  have e := entry_turn b ε P hor d J κ 0 Z γ G θ s
  rw [turn_zero] at e
  rw [e]
  unfold stP
  simp only [FH.W14.Probe.dens, leg_zero, Complex.exp_zero, one_mul, add_zero]
end

theorem lcP : LcP := by
  intro D b ε P hor d J _ _ S E _ _ c R₀ A lam N u ρ τ x h k hk
  have v := h k hk
  have w0 : ∀ Q ω, (keep (pmC d J P hor) (chosen 0 d J)).wi Q 0 ω = 1 := v.md.balg.wi0
  refine (FH.W18.Zero.lc_same (M := keep (pmC d J P hor) (chosen 0 d J)) (F := fam (chosen 0 d J) (init b ε P hor d J c.κ))
    (w := fun y ω => wP d J u ρ x lam y ω.1) (wi := fun Q y ω => wiP d J u ρ x lam Q.1 y ω.1) (wo := fun Q y ω => woP d J u ρ x lam Q.1 y ω.1)
    (φ := fun a ω => stP P hor d J u x lam b ε c.κ τ a ω.1) (fun Q ω => (wi_zero d J lam u ρ x Q.1 ω.1).trans (w0 Q ω).symm)
    (fun a ω G θ s => st_zero b ε P hor d J c.κ lam u τ x a ω.1 G θ s) c R₀ k).2 ?_
  exact v.st.lc

theorem lokP : LokP := by
  intro D b ε P hor d J _ _ S E _ _ c lam u ρ τ x Z
  have k := FH.CN.spn_lokS (init b ε P hor d J c.κ) (fun a => inferInstanceAs (IsEmpty Empty)) Z
  exact ⟨fun ω G θ s y h => k.1 ω.1 G θ s (turn 1) (left_ne_zero_of_mul h), fun ω G θ s y h => k.2 ω.1 G θ s (turn 1) (left_ne_zero_of_mul h)⟩
#print axioms lcP
#print axioms lokP
end FH.W18.Probe
/-- an alternative name -/
theorem FH.W18.lcP : FH.W14.Asm.LcP := FH.W18.Probe.lcP
#print axioms FH.W18.lcP
