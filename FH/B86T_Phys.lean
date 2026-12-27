/-
FH.B86T_Phys. `Interface.Correction`, `Interface.H8` and `C86Q.H8u` for the actual torus potential, from the scalar
stages (`Earlier`), a normalized probe family and 3σ ≤ 1. The threshold precedes R₀; the allowances and the bounds of
the functions precede ε, the volume, the stage number and the probes.
-/
import FH.B86T_Actual
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace FH.B86T.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13
open FH.C86Z FH.C86Z.Physical
open FH.W13.Phys (Output stages stage_thin)

section one
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {T E : Type} [Fintype T] [Fintype E] {c : Cst} {A R₀ B : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ}
  {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ} {N : ℕ}

theorem books_of (o : Output b ε P hor d J c A R₀ r ρ τ h N) : Books c R₀ (init b ε P hor d J c.κ) h N := by
  obtain ⟨C₅,S⟩ := o.scal
  have B := FH.B86T.books S
  have key : ∀ j, ∀ q : Pot (pmC d J P hor) × Fam (pmC d J P hor) 0, stage (CN.thin c A) R₀ (init b ε P hor d J c.κ) j = q →
      Book (CN.thin c A) R₀ j (FH.B86A.lifted (h j) (stage (CN.thin c A) R₀ (init b ε P hor d J c.κ) j).2) (c.lam R₀ j - h j) c.ν →
      Book c R₀ j (FH.B86A.lifted (h j) q.2) (c.lam R₀ j - h j) c.ν := by
    rintro j q rfl k
    exact ⟨⟨k.geo.gx,k.geo.mass,k.geo.near,k.geo.diam⟩,k.pos,k.ble,k.decay,k.r1,k.cv⟩
  exact fun j hj => key j _ (stage_thin c A R₀ _ j) (B j hj)

theorem correction_of (o : Output b ε P hor d J c A R₀ r ρ τ h N) :
    Interface.Correction b ε P hor d J c R₀ r ρ τ N h :=
  fun j hj a ω G => (o.out j hj a).bound ω G

theorem value_of (o : Output b ε P hor d J c A R₀ r ρ τ h N) (a) (ω G) :
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ size c R₀ (init b ε P hor d J c.κ) h N a := by
  have e := src_val (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) (c := c) (R₀ := R₀) (N := N) a ω G
  refine (congrArg Jet.mass e).trans_le ?_
  exact correction_of o _ (src_lt a) (src c R₀ _ N a).2 ω G
end one

set_option maxHeartbeats 1000000 in
/-- **(H8) and the pathwise corrections for the actual torus.** -/
theorem h8 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      (∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
        Interface.Probes b ε hor d J r ρ τ B →
        Interface.Moments b ε P hor d J c R₀ r ρ τ N ∧ Interface.Correction b ε P hor d J c R₀ r ρ τ N h ∧
        Books c R₀ (init b ε P hor d J c.κ) h N ∧ Interface.H8 b ε P hor d J c R₀ r ρ τ N) := by
  obtain ⟨R₁,h1,H⟩ := stages hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,-,HS⟩ := H R₀ hR
  refine ⟨h,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 N he T E _ _ r ρ τ hp
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j),fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => absurd hj (Nat.not_lt_zero j),fun a => Empty.elim a,fun a => Empty.elim a,?_⟩
    intro k i z S hL _
    rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun a => Empty.elim a, Finset.sum_empty]
    have B : Books c R₀ (init b ε P hor d J c.κ) h 0 := fun j hj => absurd hj (Nat.not_lt_zero j)
    exact (by simp : (0:ℝ) = _).trans_le (size_sum hc B k i z ∅ hL (by simp))
  · have o := HS ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he
    exact ⟨o.moments,correction_of o,books_of o,size c R₀ _ h N,value_of o,
      fun k i z S hL hS => size_sum hc (books_of o) k i z S hL hS⟩

/-- the empty probe family is normalized -/
theorem none_probes {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {B : ℝ} (hB : 1 ≤ B) :
    Interface.Probes (T := Empty) (E := Empty) b ε hor d J (FH.C86Q.noRead J) (fun _ _ => Empty.elim) (fun _ _ => Empty.elim) B := by
  have b0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨hB,?_,fun _ _ _ t => t.elim,?_,fun _ e => e.elim,?_,fun _ e => e.elim⟩
  · intro k I a _ _; simpa using mul_nonneg b0 (abs_nonneg a)
  · intro s a; simpa using b0
  · intro s v; simpa using mul_nonneg b0 (by positivity : (0:ℝ) ≤ 1 + (v.1.deg : ℝ))

set_option maxHeartbeats 1000000 in
/-- **(H8) with bounds that precede the probe family.** -/
theorem h8u {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ N, FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N → FH.C86Q.H8u b ε hor d P J c R₀ N B := by
  obtain ⟨R₁,h1,H⟩ := stages hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,-,HS⟩ := H R₀ hR
  intro ε b P hor d J _ _ e0 hσ hd h4 N he
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    refine ⟨fun a => Empty.elim a,fun _ _ _ _ a => Empty.elim a,?_⟩
    intro k i z S hL _
    rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun a => Empty.elim a, Finset.sum_empty]
    have B : Books c R₀ (init b ε P hor d J c.κ) h 0 := fun j hj => absurd hj (Nat.not_lt_zero j)
    exact (by simp : (0:ℝ) = _).trans_le (size_sum hc B k i z ∅ hL (by simp))
  · have o := HS ε b P hor d J e0 hσ hd h4 Empty Empty _ _ _ (none_probes b ε hor d J hB) N hN he
    exact ⟨size c R₀ _ h N,fun r ρ τ hp => value_of (HS ε b P hor d J e0 hσ hd h4 _ _ r ρ τ hp N hN he),
      fun k i z S hL hS => size_sum hc (books_of o) k i z S hL hS⟩

#print axioms h8
#print axioms h8u
end FH.B86T.Phys
