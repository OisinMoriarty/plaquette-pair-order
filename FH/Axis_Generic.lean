/-
Generic preservation of trajectory data under a change of entries.
-/
import FH.AR_StmtA
open MeasureTheory FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis.Gen
open Classical
variable {S: Type} [Fintype S] [LinearOrder S] (Y : Sys S)
abbrev Entries (Y : Sys S) := Y.ι → (S → Y.Λ) → (S → Y.Λ) → ℂ
def change (Y : Sys S) (u v : Entries Y) := {Y with m0 := u, m1 := v}
variable (u v : Entries Y)
local notation "𝐘" => change Y u v
omit [Fintype S] in
theorem stack (ω : Y.Ω) (i : ℕ) :
    stk (Y:=(𝐘)) ω.1.2.1 ω.1.2.2 i = stk (Y:=Y) ω.1.2.1 ω.1.2.2 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [stk, ih]
    rfl
omit [Fintype S] in
theorem states (ω : Y.Ω) (t : ℝ) :
    stt (Y:=(𝐘)) ω t = stt (Y:=Y) ω t := stack Y u v ω _

omit [Fintype S] in
theorem consistent (ω : Y.Ω) :
    Valid (Y:=(𝐘)) true ω ↔ Valid (Y:=Y) true ω := by
  constructor
  · intro h
    refine ⟨h.off,?_,h.fail,?_⟩
    · intro k x hx
      rw [← stack Y u v ω]
      exact h.inp k x hx
    · rw [if_pos rfl,← stack Y u v ω]
      simpa only [if_pos rfl] using h.seam
  · intro h
    refine ⟨h.off,?_,h.fail,?_⟩
    · intro k x hx
      rw [stack Y u v ω]
      exact h.inp k x hx
    · rw [if_pos rfl,stack Y u v ω]
      simpa only [if_pos rfl] using h.seam

theorem footprint (τ : ℝ) (J : ℕ) (ω : Y.Ω) : foot (Y:=(𝐘)) τ J ω = foot (Y:=Y) τ J ω := by
  unfold foot Fset
  simp_rw [states Y u v ω]
  rfl

theorem support (τ : ℝ) (J : ℕ) (Z : Finset (S × Fin J)) :
    ((𝐘).ref (J * τ)).restrict {ω | Valid (Y:=(𝐘)) true ω ∧ foot (Y:=(𝐘)) τ J ω = Z} =
    (Y.ref (J * τ)).restrict {ω | Valid (Y:=Y) true ω ∧ foot (Y:=Y) τ J ω = Z} := by
  have h : {ω : Y.Ω | Valid (Y:=(𝐘)) true ω ∧ foot (Y:=(𝐘)) τ J ω = Z} =
      {ω : Y.Ω | Valid (Y:=Y) true ω ∧ foot (Y:=Y) τ J ω = Z} := by
    ext ω
    simp only [Set.mem_setOf,consistent Y u v ω,footprint Y u v τ J ω]
  exact congrArg (Y.ref (J * τ)).restrict h

theorem sign (ω : Y.Ω) (k : Fin ω.1.1) :
    sgnv (Y:=(𝐘)) ω k = sgnv (Y:=Y) ω k := by
  unfold sgnv
  simp_rw [stack Y u v ω]
  rfl

theorem rate (μ β : ℝ) (ω : Y.Ω) :
    decay (Y:=(𝐘)) μ β ω = decay (Y:=Y) μ β ω := by
  unfold decay
  simp_rw [states Y u v ω]
  rfl

theorem tilt (κ Cs τ gt : ℝ) (J : ℕ) (Z : Finset (S × Fin J)) (ω : Y.Ω) :
    AR.tilt (Y:=(𝐘)) κ Cs τ gt J Z ω = AR.tilt (Y:=Y) κ Cs τ gt J Z ω := by
  unfold AR.tilt kZ Tfail
  simp_rw [states Y u v ω]
  rfl
end FH.RiskH.Axis.Gen
#print axioms FH.RiskH.Axis.Gen.support
#print axioms FH.RiskH.Axis.Gen.tilt
