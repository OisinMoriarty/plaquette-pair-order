/-
FH.W13_Interface. Statements that group A of H.13 (modules W13_*, W13L_*) of H.13 is to supply to groups B (C86*) and C (D84G, J86*, V84*, Q84*).

STATUS: DEFINITIONS OF PROPOSITIONS ONLY. NOTHING IN THIS FILE IS PROVED. Every Prop below marked INPUT must be
carried as an explicit hypothesis by its users until a theorem with exactly that type is named in a W13_ or B86 file.
All statements are for the actual torus family init = famC (F0B ...) at one admissible parameter point. The probe
family is finite and arbitrary; no constant may depend on the number of its coordinates.
-/
import FH.C86Z_Prefix
import FH.C86P_Region
import FH.W13_Label
import FH.B86T_Prefix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W13.Interface
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

/-- Normalization of a finite probe family (text: |a|,|z|,|l|,|v| ≤ 1). `read` is the sup-plus-variation norm of a
density leg: a step inside one closed unit time cell costs B times its height, whatever the number of coordinates. A
vertex costs B per leg and per unit of degree. This is a CONDITION ON THE PROBES, to be checked by the user of a family. -/
structure Probes (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (B : ℝ) : Prop where
  one : 1 ≤ B
  read : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
    ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|
  readm : ∀ {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ), Measurable (Function.uncurry f) → (∀ ω u, |f ω u| ≤ 6) →
    ∀ t, Measurable fun ω => r.read t (f ω)
  ord : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B
  ordm : ∀ a e, Measurable fun s => ρ s a e
  vert : ∀ s v, ∑ e, ‖τ s v e‖ ≤ B * (1 + (v.1.deg : ℝ))
  vertm : ∀ v e, Measurable fun s => τ s v e

variable (c : Cst) (R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

/-- the probed potential at the start of stage N, at zero source -/
abbrev potN (N : ℕ) := (torus b ε P hor d J c.κ r ρ τ c R₀ N 0).pot
abbrev scalN (N : ℕ) := (stage c R₀ (init b ε P hor d J c.κ) N).1

/-! ### H.6 -/

/-- INPUT. Convergence and integrability at every stage below N (needed by `H8a_pref` in group B of H.13 (modules C86*)). -/
def Moments (N : ℕ) : Prop :=
  PrefixMoments (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) N

/-- INPUT. The pathwise jet norm of every eligible correction, with the enlarged allowance `exp (h j · m)`.
The power 67 is absolute. -/
def Correction (N : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)}, ∀ ω G,
    (correctionJ (inside P hor d J r ρ 0) (potN b ε P hor d J c R₀ r ρ τ j)
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1) (c.Rj R₀ j) ω G).mass ≤
    c.Rj R₀ j ^ 67 * (FH.B86A.liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a.1)).book c.c₀

/-- INPUT. (H8) for the actual torus potential. `gen a` is the stage at which the function a was made. -/
def H8 (N : ℕ) : Prop := ∃ f : (scalN b ε P hor d J c R₀ N).ι → ℝ,
  (∀ a ω G, ((potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ f a) ∧
  ∀ (k i : ℕ) (z : RC d J) (S : Finset (scalN b ε P hor d J c R₀ N).ι),
    FH.B86T.Large (FH.B86T.jetC c.Cv k) (67+9+k) c.ν R₀ →
    (∀ a ∈ S, i ≤ (scalN b ε P hor d J c R₀ N).gen a ∧ z ∈ (scalN b ε P hor d J c R₀ N).sup a) →
    ∑ a ∈ S, (1 + (pmC d J P hor).diam ((scalN b ε P hor d J c R₀ N).sup a))^k * f a ≤
      FH.HR.dlt (FH.B86T.jetC c.Cv k) 67 c.ν c.ϱ R₀ i k

/-- INPUT. All of H.6 at one point, from the zero-rate scalar stages alone. R₁ depends on the constants and on B only. -/
def H6 (A B m₀ : ℝ) : Prop := ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → ε ≤ Real.exp (-R₀) → |P.τ * P.μ| ≤ m₀ → Even d → 4 ≤ d →
  ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
  Probes b ε hor d J r ρ τ B → ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
    Moments b ε P hor d J c R₀ r ρ τ N ∧ (∃ h, Correction b ε P hor d J c R₀ r ρ τ N h) ∧ H8 b ε P hor d J c R₀ r ρ τ N

/-! ### H.9 -/

/-- the slots with exactly one leg, of event type -/
def oneEvent (A : Jet (Coord T (Pl d) E)) (S : Finset E) : ℝ :=
  ∑ s : Fin 4, ∑ e ∈ S, ‖A (Function.update Slot.vacant s (some (.inr e)))‖

/-- INPUT. (H12), pathwise. `S` collects the event coordinates carried by the time interval of length δ. -/
def H9 (N : ℕ) (Cs δ₀ δ : ℝ) (S : Finset E) : Prop := ∀ ω G z,
  oneEvent d ((potN b ε P hor d J c R₀ r ρ τ N).on {z} ω G) S ≤ FH.HR.varpi Cs (1/2) c.ν δ₀ R₀ δ

/-! ### H.7: the probed path law -/

/-- the probed factor of one whole history: every ordinary event and the actual density of the empty list -/
def wholeJ (γ : HB d J) : Jet (Coord T (Pl d) E) :=
  pathJ 1 (fun t x => r.read t fun u => ((vl γ.1 x u).n : ℝ)) (fun _ => 1)
    (fun i : Fin γ.1.1.1 => match γ.1.1.2.2 i with
      | .inl a => ρ (γ.1.2 i) (.inl a)
      | .inr _ => 0) 0

/-- `Z^Φ_per · 𝔼 e^W`, the empty list at stage N -/
def effJ (N : ℕ) : Jet (Coord T (Pl d) E) :=
  intJ (muB P J 0 ∅) fun γ => wholeJ d J r ρ γ * expJ ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅)

/-- `Z^Φ_per` -/
def Zeff (N : ℕ) : ℝ := ∫ γ, Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re ∂muB P J 0 ∅

/-- the positive law `ℙ` of (H10) -/
def law (N : ℕ) : Measure (HB d J) := (muB P J 0 ∅).withDensity fun γ =>
  ENNReal.ofReal (Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Zeff b ε P hor d J c R₀ N)

/-- INPUT. H.7. `Zex` is the jet of the exact doubled trace with the same probes, to be given by the operator side.
Neither its construction nor this comparison is proved anywhere. -/
def H7 (N : ℕ) (η : ℝ) (Zex : Jet (Coord T (Pl d) E)) : Prop :=
  0 < Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (law b ε P hor d J c R₀ N) ∧
    (Zex - effJ b ε P hor d J c R₀ r ρ τ N).mass ≤ η * Zeff b ε P hor d J c R₀ N

end FH.W13.Interface
