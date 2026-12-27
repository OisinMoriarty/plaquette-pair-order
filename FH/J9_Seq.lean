/- The placement problem, phrased entirely in terms of the actual
   tilted parent law. Its good event need not constrain the current
   inside the core. J8's change-of-tilt estimate handles that step. -/
import FH.J9_Good
import FH.J9_Collect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.DR FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j k : ℕ} {z v : V3_D} {D δ : ℝ}


structure Best (S : State) (str : ℝ) (Q : Box) (b : V3_D) (lam : Record) : Prop where
  wall : Unrestricted str Q lam
  near : lower ((openSup S str Q b).toReal - 1) (Zfree S b .open_ Q lam)

lemma best_ex {str : ℝ} (h : ((openSup S str Q b).toReal : EReal) = openSup S str Q b) :
    ∃ lam, Best S str Q b lam := by
  have e : (((openSup S str Q b).toReal-1:ℝ):EReal) < openSup S str Q b :=
    (EReal.coe_lt_coe_iff.2 (sub_lt_self _ one_pos)).trans_eq h
  unfold openSup at e
  obtain ⟨lam,hl⟩ := lt_iSup_iff.mp e
  obtain ⟨u,hu⟩ := lt_iSup_iff.mp hl
  exact ⟨lam,u,hu.le⟩

lemma Best.wall16 {str : ℝ} (h : Best S str Q b lam) (hs : str ≤ 16) :
    Unrestricted 16 Q lam := by
  intro a ha
  obtain ⟨x,t,t',f,u⟩ := h.wall a ha
  exact ⟨x,t,t',f,u.trans hs⟩

def floorSize (d : ℝ) (k : ℕ) := d / 2^(k+1)
def allowance (P : Params) (d : ℝ) := d^(2 + 3*P.σ)

def Hit (S : State) (Q : Box) (lam : Record) (a ω : ℝ) (z v : V3_D)
    (V : Box) (k : ℕ) (hk : 5 ≤ k) : Prop :=
  ∃ f : List Ev → ℝ≥0∞, Meas f ∧
    Reads (coreBox V k hk) lam f (ticket S.P a ω v V k hk lam (allowance S.P V.s)) ∧
    Zfree S (a • z) .open_ Q lam ≤ er (Real.exp 4) * hist S (a • z) Q lam f

def Place (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
    ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
  ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0,
  ∃ c₁ > 0, ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
  ∀ lam, Best S c.str Q (a • z) lam →
  ∀ o : Site, ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 1 ∧ er c₁ ≤ volume Θ ∧
  ∀ θ ∈ Θ, ∃ V : Box, V.IsNearCube 0 ∧ V.s = dj D j ∧
    (cp : ℤ) ∣ V.x1 - o.1 ∧ (cp : ℤ) ∣ V.x2 - o.2 ∧ (∃ i : ℤ, V.t0 = θ + i) ∧
    FHGR.InB Q (coreBox V k hk) (floorSize V.s k) ∧
    Hit S Q lam a ω z v V k hk

end FH.J9
#print axioms FH.J9.best_ex
