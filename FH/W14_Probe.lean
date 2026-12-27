/-
FH.W14_Probe. The path model of the torus with four REAL probes in place of the physical field: DEFINITIONS and the
INPUT statements `ModP`, `MdP`, `StartP`. PROVED HERE: only the value at strength 0 and the splitting w = wi * wo.

`y : Fld` carries the strengths. The coordinates `x i` of the probes are fixed; `lam` rescales all strengths, it may depend
on d, J, the times and the slopes. Only `w, wi, wo` of `pmC` are replaced; measures, kernels, records, admission are the same.
The factors are those of `C86Z.Physical.inside` and `W13.Interface.wholeJ`: exp of the sampled density, and 1 + slope at
every MOVE; in `wiP` the density is `C86B.proxy` and only the events of the base are read. A free pin has factor 1: `KiB` does
not count it, so a slope there would break `Den6.wchg`. At rate 0 the retained histories have no free pin (`General.Bare`), so on
`NP.General.chosen 0 d J` this is the factor of `wholeJ`.
-/
import FH.C86Z_Inside
import FH.W13_Interface
import FH.PF_Md
import FH.W14_Twist
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.W14.Probe
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.PF

variable (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type}
  (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (lam : ℝ)

/-- the linear form of the strengths -/
def leg (y : C.Fld) (f : Coord T (Pl d) E → ℂ) : ℂ := ∑ i, ((lam : ℂ) * y i) * f (x i)

/-- exposure of a charge record, read at the times u -/
def dens (y : C.Fld) (h : Pl d → ℝ → ℝ) : ℂ := Complex.exp (leg d x lam y (exposure fun t p => (h p (u t) : ℂ)))

/-- factor of an action -/
def evw (y : C.Fld) (s : ℝ) : Ac d → ℂ
  | .inl a => if isMv (.inl a : Ac d) = true then 1 + leg d x lam y (eventOnly fun e => (ρ s (.inl a) e : ℂ)) else 1
  | .inr _ => 1

def wP (y : C.Fld) (γ : HB d J) : ℂ :=
  dens d u x lam y (fun p t => ((vl γ.1 p t).n : ℝ)) * ∏ i, evw d ρ x lam y (γ.1.2 i) (γ.1.1.2.2 i)
def wiP (Q : Box) (y : C.Fld) (γ : HB d J) : ℂ :=
  dens d u x lam y (C86B.proxy Q J γ.1) * ∏ i, if inA Q J (γ.1.2 i, γ.1.1.2.2 i) then evw d ρ x lam y (γ.1.2 i) (γ.1.1.2.2 i) else 1
def woP (Q : Box) (y : C.Fld) (γ : HB d J) : ℂ :=
  dens d u x lam y (fun p t => if inS Q p ∧ inT Q J t then 0 else ((vl γ.1 p t).n : ℝ)) *
    ∏ i, if inA Q J (γ.1.2 i, γ.1.1.2.2 i) then 1 else evw d ρ x lam y (γ.1.2 i) (γ.1.1.2.2 i)

/-- **the path model with probes** -/
abbrev pmP : PM := FH.W14.Twist.tw (pmC d J P hor) (wP d J u ρ x lam) (fun Q => wiP d J u ρ x lam Q.1) (fun Q => woP d J u ρ x lam Q.1)

theorem leg_zero (f : Coord T (Pl d) E → ℂ) : leg d x lam 0 f = 0 := by simp [leg]
theorem wP_zero (γ : HB d J) : wP d J u ρ x lam 0 γ = 1 := by
  have h : ∀ s a, evw d ρ x lam 0 s a = 1 := fun s a => by cases a <;> simp only [evw, leg_zero, add_zero, ite_self]
  simp only [wP, dens, leg_zero, h, Complex.exp_zero, Finset.prod_const_one, mul_one]
theorem split (Q : Box) (y : C.Fld) (γ : HB d J) : wP d J u ρ x lam y γ = wiP d J u ρ x lam Q y γ * woP d J u ρ x lam Q y γ := by
  unfold wP wiP woP dens
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Complex.exp_add]
  congr 1
  · congr 1; unfold leg; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add]; congr 1
    rcases x i with ⟨t, p⟩ | e
    · simp only [exposure, C86B.proxy]; split_ifs <;> simp
    · simp [exposure]
  · exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
#print axioms split

/-! ### the start family -/
section start
variable {D : Local} (b : SBas D) (ε κ : ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ)
/-- coefficient of a primitive label: value at `turn 1`, readout of `C86B.extra`, factor 0 on a skew letter and 1 on others, plus slope.
This is `Physical.primaryJ` along the strengths y -/
def stP (Z : (init b ε P hor d J κ).ι) : FH.W14.Twist.Fn ((init b ε P hor d J κ).lab Z) := fun γ G θ s y =>
  ((init b ε P hor d J κ).lab Z).f γ G θ s (turn 1) *
    (dens d u x lam y (C86B.extra (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (κ := κ) ⟨Z,θ⟩) *
      ∏ i : Fin θ.1.1.1, (factor b ε hor d 0 (θ.1.1.2.1 i) + leg d x lam y (eventOnly fun e => (τ (θ.1.2 i) (θ.1.1.2.1 i) e : ℂ))))
/-- **the probed start family** -/
def famP : Fam (pmP P hor d J u ρ x lam) 0 :=
  FH.W14.Twist.tF (M := pmC d J P hor) (wP d J u ρ x lam) (fun Q : CbB d J => wiP d J u ρ x lam Q.1) (fun Q : CbB d J => woP d J u ρ x lam Q.1) (init b ε P hor d J κ) (stP P hor d J u x lam b ε κ τ)
end start

open FH.RiskH.NP.Part (keep moves agrees)
open FH.RiskH.NP.General (chosen)

/-- INPUT. `Mod6` for the probed model on the retained histories, for all small strengths, from `Mod6` for the actual model on the
same histories (this is what `RQ.EarlierT` gives). (C2) is `W14.Crude.crude_ptQ` and needs cC2 P ≤ c.Cn, which is NOT part of EarlierT. -/
def ModP : Prop := ∀ (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (T E : Type) [Fintype T] [Fintype E]
  (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (c : Cst) (C₅ R₀ B : ℝ) (ok : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop),
  0 ≤ P.τ → R6.cC2 P ≤ c.Cn → c.ys ≤ 1 / 8 → 0 < C₅ → (∀ X G, ok X G → BalB (d := d) (J := J) G) → (∀ t, 0 ≤ u t ∧ u t ≤ J) →
  (∀ a e, Measurable fun s => ρ s a e) → (∀ s a e, |ρ s a e| ≤ B) →
  Mod6 (keep (pmC d J P hor) (chosen 0 d J)) (mGB d J) (moves (pmC d J P hor) (chosen 0 d J) KiB) ok 0 (agrees (pmC d J P hor) (chosen 0 d J) agB) c C₅ R₀ →
  ∃ l₀ > 0, ∀ lam : ℝ, 0 < lam → lam ≤ l₀ →
    Mod6 (keep (pmP P hor d J u ρ x lam) (chosen 0 d J)) (mGB d J) (moves (pmP P hor d J u ρ x lam) (chosen 0 d J) KiB) ok 0
      (agrees (pmP P hor d J u ρ x lam) (chosen 0 d J) agB) c C₅ R₀

/-- INPUT. `Md5` for the probed model, and an integrable majorant of the whole density, uniform in the marks. To be tested first:
`cut.wo_ext` when a sample time is 0, J or on a face of the cube. -/
def MdP : Prop := ∀ (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (T E : Type) [Fintype T] [Fintype E]
  (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (B : ℝ),
  0 ≤ P.τ → (∀ t, 0 ≤ u t ∧ u t ≤ J) → (∀ a e, Measurable fun s => ρ s a e) → (∀ s a e, |ρ s a e| ≤ B) →
  ∃ l₀ > 0, ∀ lam : ℝ, 0 < lam → lam ≤ l₀ → Md5 (pmP P hor d J u ρ x lam) (mGB d J) 0 agB (1 / 8) ∧
    ∃ (m : HB d J → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ y : C.Fld, ‖y‖ ≤ 1 / 8 → ∀ γ, ‖wP d J u ρ x lam y γ‖ ≤ m γ) ∧
      ∀ G, Integrable m (muB P J 0 G) ∧ ∫ γ, m γ ∂muB P J 0 G ≤ K

/-- INPUT (offered). **Input C.0 for the probed start family**, with the SAME amplitudes and the same bound 1 in (B₀), for all small
strengths. The room is in `swF_le`: a letter of degree m has the weight exp(m/8), and a failed label the rate 6/8.
Not claimed at rate g ≠ 0. -/
def StartP : Prop := ∀ {D : Local}, D.Good → ∀ (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (T E : Type) [Fintype T] [Fintype E]
  (u : T → ℝ) (ρ : ℝ → Ac d → E → ℝ) (τ : ℝ → (Ysy b ε hor d).V → E → ℝ) (x : Fin 4 → Coord T (Pl d) E) (c : Cst) (lam₀ B : ℝ),
  0 < ε → Even d → 4 ≤ d → 0 ≤ c.κ → 0 < c.ys → c.ys ≤ 1 / 8 → (∀ t, 0 ≤ u t ∧ u t ≤ J) →
  (∀ v e, Measurable fun s => τ s v e) → (∀ s v e, |τ s v e| ≤ B * (1 + (v.1.deg : ℝ))) →
  R6.In5 (M := pmC d J P hor) (mGB d J) agB c lam₀ 14 (init b ε P hor d J c.κ) →
  ∃ l₀ > 0, ∀ lam : ℝ, 0 < lam → lam ≤ l₀ →
    R6.In5 (M := pmP P hor d J u ρ x lam) (mGB d J) agB c lam₀ 14 (famP P hor d J u ρ x lam b ε c.κ τ)
end FH.W14.Probe
