/-
Q84_NeedA. What group C of H.13 (modules Q84_*, V84*) needs from group A of H.13 (modules W13_*, W13L_*) beyond FH/W13_Interface.lean.

STATUS: DEFINITIONS OF PROPOSITIONS ONLY. NOTHING HERE IS PROVED. ALL INPUT.

Why `Interface.H7` does not suffice for the third and fourth derivative.
There the densities sit at the time of the event (distance h, h → 0). A finite
family couples them only through m short event bins, each with density times of
its own. A family with all these times has m samples in one unit cell, so
`Interface.Probes` holds only with B ≥ m; separate families cost m·η. Either
way h → 0 is not reached at a fixed η. The bound needed is for the SUM over the
bins with the density times chosen separately in each bin.
`Interface.H7` does suffice for the ratio and for the density moment
(V84Z.ratio, V84Z.density_gibbs).
-/
import FH.V84Z_Density

open MeasureTheory FH.HI
noncomputable section
namespace FH.Q84.Need
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z

variable {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)

/-- the slope e restricted to the bin k; times in units of the cell -/
def cutO {m : ℕ} (I : Fin m → Set ℝ) : ℝ → Ac d → Fin m × E → ℂ :=
  fun s a e => if s ∈ I e.1 then ρ s a e.2 else 0
def cutV {m : ℕ} (I : Fin m → Set ℝ) : ℝ → (Ysy b ε hor d).V → Fin m × E → ℂ :=
  fun s v e => if s ∈ I e.1 then τ s v e.2 else 0
/-- the same on the operator side, where time has length D.τ per cell -/
def cutM (D : Local) {m : ℕ} (I : Fin m → Set ℝ) :
    ℝ → Fin m × E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  fun s e => if s / D.τ ∈ I e.1 then O s e.2 else 0

/-- exact minus effective jet for bins I and density times u -/
def res (N : ℕ) {m : ℕ} (I : Fin m → Set ℝ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Jet (Coord T (Pl d) (Fin m × E)) :=
  zex (model D ε μ d J u (cutM d O D I)) -
    effJ b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ I) (cutV b ε hor d τ I) N

/-- finitely many disjoint measurable bins on the time circle -/
structure Bins (J m : ℕ) (I : Fin m → Set ℝ) : Prop where
  meas : ∀ k, MeasurableSet (I k)
  disj : ∀ i j, i ≠ j → Disjoint (I i) (I j)
  sub : ∀ k, I k ⊆ Set.Ioc 0 (J:ℝ)

/-- coefficients of the third derivative with the event in the bin k:
slot 0 the event, slot 2 empty, slots 1 and 3 density or empty -/
def in3 {m : ℕ} (k : Fin m) (v : Slot (Coord T (Pl d) (Fin m × E))) : Prop :=
  (∃ e, v 0 = some (.inr (k,e))) ∧ v 2 = none ∧ ∀ e, v 1 ≠ some (.inr e) ∧ v 3 ≠ some (.inr e)

/-- fourth derivative: slots 0 and 2 the events, in the bins k and l -/
def in4 {m : ℕ} (k l : Fin m) (v : Slot (Coord T (Pl d) (Fin m × E))) : Prop :=
  (∃ e, v 0 = some (.inr (k,e))) ∧ (∃ e, v 2 = some (.inr (l,e))) ∧
    ∀ e, v 1 ≠ some (.inr e) ∧ v 3 ≠ some (.inr e)

/-- INPUT. H.7 at order three, local in the event time. The density times may
depend on the bin; η does not depend on the number m of bins. -/
def Local3 (N : ℕ) (η : ℝ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ (u : Fin m → T → ℝ) (hu : ∀ k t, 0 ≤ u k t ∧ u k t ≤ J),
    ∑ k, ∑ v, (if in3 d k v then ‖res b ε μ P hor d J c R₀ ρ τ O N I (u k) (hu k) v‖ else 0) ≤
      η * Zeff b ε P hor d J c R₀ N

/-- INPUT. The same at order four, local in both event times. -/
def Local4 (N : ℕ) (η : ℝ) : Prop :=
  ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ (u : Fin m → Fin m → T → ℝ)
    (hu : ∀ k l t, 0 ≤ u k l t ∧ u k l t ≤ J),
    ∑ k, ∑ l, ∑ v, (if in4 d k l v then
      ‖res b ε μ P hor d J c R₀ ρ τ O N I (u k l) (hu k l) v‖ else 0) ≤
      η * Zeff b ε P hor d J c R₀ N

/-- INPUT. The request to group A of H.13 (modules W13_*, W13L_*) at one point, for one family of slopes (ρ,τ)
and its operator counterpart O. That (ρ,τ) and O belong together (rate
D84G.rate and current Je of a bond) is part of the request.
* `sharp`: `Interface.H7` for the exact jet itself, not for an unnamed `Zex`;
* `int`: integrability of the integrand of `effJ`; `Interface.Moments` stops at
  the trial formula at the stages below N;
* `meas`: measurability of the scalar potential;
* `three`, `four`: the local forms. -/
structure Request (N : ℕ) (η : ℝ) : Prop where
  small : η ≤ (Nn d ^ 40)⁻¹
  sharp : ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O))
  int : ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    EffInt b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ I) (cutV b ε hor d τ I) N
  intw : ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N
  meas : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re
  three : Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N η
  four : Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N η

end FH.Q84.Need
