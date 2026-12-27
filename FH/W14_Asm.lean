/-
FH.W14_Asm. The assembly of `Final.IndepP`: STATEMENTS. Every `def … : Prop` here and `Probe.StartP`, `Probe.MdP`, `Probe.ModP`
is INPUT until a theorem of exactly that type is named. `AsmP` is the implication from all of them to `IndepP`; it is INPUT too.

One point: retained histories T = `chosen 0 d J`; model `keep (pmP …) T`; family `fam T (famP …)`; admissibility `okS`, the one of the
actual family. c, R₀, A are those of `RQ.EarlierT` and are never changed. The strength lam is chosen last, after everything else.
ρ', τ' are the REAL slopes; ζ is the phase; the change of variables is `chg`, so that lam and ζ disappear in the jets.
-/
import FH.W14_Final
import FH.W14_Probe
import FH.W14_Crude
import FH.Clip_NP_Spin_Book
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Asm
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W13 FH.W14.Probe FH.W14.Rel FH.W14.Twist
open FH.RiskH.NP.Part (keep moves agrees fam)
open FH.RiskH.NP.General (chosen)
open FH.R6.CN (LCrS LokS)
open FH.RiskH.NP.Spin (lw Book)

section point
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E]
  (c : Cst) (R₀ A lam : ℝ) (u : S → ℝ) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E)

abbrev MP : PM := keep (pmP P hor d J u ρ' x lam) (chosen 0 d J)
abbrev FP : Fam (MP P hor d J lam u ρ' x) 0 := fam (chosen 0 d J) (famP P hor d J u ρ' x lam b ε c.κ τ')
abbrev okS : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop := FH.PB.Spn (M := pmC d J P hor) (init b ε P hor d J c.κ)

/-- the phase of a coordinate: 1 on densities, ζ on events -/
def zc (ζ : E → ℂ) : Coord S (Pl d) E → ℂ | .inl _ => 1 | .inr e => ζ e
/-- change of variables -/
def chg (ζ : E → ℂ) (z : C.Fld) : C.Fld := fun i => zc d ζ (x i) * z i / lam

/-- complex slopes from real ones -/
def cx {X : Type} (ζ : E → ℂ) (f : ℝ → X → E → ℝ) : ℝ → X → E → ℂ := fun s a e => ζ e * f s a e
end point

/-! ### the open statements -/
/-- INPUT. LCrS reads the potential at y = 0 only, and there the probed stages are the actual ones: route
`Twist.twist`, `C86Z.proj_stage` on both sides, `entry_turn`, then `Single.st.lc`. No smallness, no induction C.13. -/
def LcP : Prop := ∀ {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (S E : Type) [Fintype S] [Fintype E]
  (c : Cst) (R₀ A lam : ℝ) (N : ℕ) (u : S → ℝ) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E),
  RQ.EarlierT b ε P hor d J c R₀ A N → ∀ k < N,
    LCrS (MP P hor d J lam u ρ' x) (okS b ε P hor d J c) 0 (c.Rj R₀ k)
      (stage c R₀ (FP b ε P hor d J c lam u ρ' τ' x) k).1 c.r₀ c.K c.Ccl c.ccl A

/-- INPUT. A probed coefficient is nonzero only where the actual one at `turn 1` is -/
def LokP : Prop := ∀ {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (S E : Type) [Fintype S] [Fintype E]
  (c : Cst) (lam : ℝ) (u : S → ℝ) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord S (Pl d) E) (Z),
  LokS (M := MP P hor d J lam u ρ' x) (okS b ε P hor d J c) ((FP b ε P hor d J c lam u ρ' τ' x).lab Z)

/-- INPUT. The threshold: it exists before the volume, from C.10 for constants with C₄ ≥ 69984 C_v² -/
def ThrP : Prop := ∀ (c : Cst) (A : ℝ), c.Ok → (lw c A).Ok → 69984 * c.Cv ^ 2 ≤ c.C4 →
  ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → R6.Th (lw c A) c5 R₀ ∧ FH.RiskH.NP.Track.Bound (lw c A) c5 14 R₀

/-- INPUT (me). The jets of the inner density on T -/
def RwP : Prop := ∀ (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (S E : Type) [Fintype S] [Fintype E]
  (lam r : ℝ) (u : S → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ρ' : ℝ → Ac d → E → ℝ) (ζ : E → ℂ) (x : Fin 4 → Coord S (Pl d) E), 0 < lam → 0 < r →
  RW (M := MP P hor d J lam u ρ' x) x r (chg d lam x ζ)
    (RQ.resW (M := pmP P hor d J u ρ' x lam) (chosen 0 d J) ⟨(inside P hor d J (Readout.sample u hu) (cx ζ ρ') 0).wi⟩)

/-- INPUT (me). The jets of the start family -/
def RfP : Prop := ∀ {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (S E : Type) [Fintype S] [Fintype E]
  (c : Cst) (lam r : ℝ) (u : S → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ρ' : ℝ → Ac d → E → ℝ) (τ' : ℝ → (Ysy b ε hor d).V → E → ℝ) (ζ : E → ℂ)
  (x : Fin 4 → Coord S (Pl d) E), 0 < lam → 0 < r → ∀ Z γ G θ s,
  Tj x r (fun z => ((FP b ε P hor d J c lam u ρ' τ' x).lab Z).f γ G θ s (chg d lam x ζ z))
    (((primaryJ b ε P hor d J c.κ (Readout.sample u hu) (cx ζ τ') 0).lab Z).val γ.1 G θ s)

/-- INPUT (me). The jets of the whole density on T -/
def RdP : Prop := ∀ (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (S E : Type) [Fintype S] [Fintype E]
  (lam r : ℝ) (u : S → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ρ' : ℝ → Ac d → E → ℝ) (ζ : E → ℂ) (x : Fin 4 → Coord S (Pl d) E), 0 < lam → 0 < r →
  ∀ γ : (MP P hor d J lam u ρ' x).Hist, Tj x r (fun z => (MP P hor d J lam u ρ' x).w (chg d lam x ζ z) γ)
    (Interface.wholeJ d J (Readout.sample u hu) (cx ζ ρ') γ.1)

/-- **the target**: a threshold for every c, A -/
def IndepAll : Prop := ∀ (D : Local) (c : Cst) (A : ℝ), c.Ok → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ FH.W14.Final.IndepP D c A R₁
/-- INPUT (me). The assembly -/
def AsmP : Prop := StartP → MdP → ModP → LcP → LokP → ThrP → RwP → RfP → RdP → IndepAll
end FH.W14.Asm
