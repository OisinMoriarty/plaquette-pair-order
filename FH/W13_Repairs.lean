/-
FH.W13_Repairs. Corrected forms next to statements that are in use. Nothing in use is changed.

1. `H6s`: `Interface.H6` quantifies over every `P : Params`. The weights bound uses 3 σ ≤ 1 (admission allows s^(2+3σ)
   half-actions), and P.τ ≥ 0 is needed for integrability. No counterexample to H6 without them is claimed.
2. `far`: `C86Q.Couplings` puts no locality on w, so an admissible q can couple a vertex to a bond anywhere on the torus.
   `C86Q.Located` for all q has therefore no support argument in the channel 0. Repair: `LocalC`. No proof of the
   negation of `Located` is claimed.
3. `correction`: the one-label bound, PROVED, in the form of `Interface.Correction`.
-/
import FH.W13_Law
import FH.PA_Pref
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Repairs
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.C86Q

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params} {d J : ℕ} [NeZero d] [NeZero J]

/-- the condition on σ holds for the actual parameters `Pm'` -/
theorem sigma_ok {F : FHG.Fix3} (h : FH.B.ExpOk F.X.P₀) (q : FHG.Par) (μ m : ℝ) : 3 * (Pm' D F q μ m).σ ≤ 1 := by
  have e : (Pm' D F q μ m).σ = F.X.P₀.σ := rfl
  rw [e]
  linarith [h.s7,h.s0]

/-- every bond of the torus carries unit coupling to every vertex in an admissible family of couplings -/
theorem far (i₀ : Link d) : ∃ q : Couplings b ε hor d, ∀ v, q.w v i₀ = 1 := by
  refine ⟨⟨fun _ _ => 0,fun _ i => if i = i₀ then 1 else 0,fun a i => ?_,fun v => ?_⟩,fun v => if_pos rfl⟩
  · have : 0 ≤ onLink i a := by
      unfold onLink
      split
      · split_ifs <;> norm_num
      · exact le_rfl
    simpa using this
  · have e : ∑ i : Link d, |(if i = i₀ then (1:ℝ) else 0)| = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e]
    have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
    linarith

/-- the missing clause: w lives on the assigned set of the vertex -/
def LocalC (q : Couplings b ε hor d) : Prop :=
  ∀ v i, q.w v i ≠ 0 → vP d i.fst ∈ (Ysy b ε hor d).X v.1 ∧ vP d i.snd ∈ (Ysy b ε hor d).X v.1

/-- `Located` with the missing clause. INPUT. -/
def LocatedL (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  LocalC q → Located b ε hor d q h₂ P J c R₀ N

/-- `Interface.H6` with the two missing conditions on P. INPUT in its clause H8 only (see `correction`, `moments`). -/
def H6s (D : Local) (c : Cst) (A B : ℝ) : Prop := ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params)
  (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
  ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
  Interface.Probes b ε hor d J r ρ τ B → ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
    Interface.Moments b ε P hor d J c R₀ r ρ τ N ∧ (∃ h, Interface.Correction b ε P hor d J c R₀ r ρ τ N h) ∧
      Interface.H8 b ε P hor d J c R₀ r ρ τ N

/-- **`Interface.Correction` for the actual model**; the allowances h depend on R₀ only -/
theorem correction (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      Interface.Correction b ε P hor d J c R₀ r ρ τ N h := by
  obtain ⟨R₁,h1,H⟩ := FH.W13.Phys.stages hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,_,o⟩ := H R₀ hR
  refine ⟨h,fun ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N he j hj a ω G => ?_⟩
  exact ((o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N (Nat.zero_lt_of_lt hj) he).out j hj a).bound ω G

#print axioms sigma_ok
#print axioms far
#print axioms correction
end FH.W13.Repairs
