/-
FH.Y7_Tail. Summing the later stages including all supports with pins.
-/
import FH.Y7_Inc
import FH.C13_Cube
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal
open FH FH.HX.Cu FH.BR FH.C13 FHG FHGR.U FHGR.U.W FHGR.U.X
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {D C μ m g s₀ C₁₇ CK Cl Cy u a b ε : ℝ} {j J i d : ℕ} {y : FHG.Fld}
    {Φ Ψ Υ : FHG.MPot} {Q : Box}

/-- The history and the marks may be held fixed during the cell sum. -/
def FDiff (δ : ℝ) (Φ Ψ : FHG.MPot) : Prop :=
  ∀ x mk (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) →
    ∑ X ∈ T, |Φ X x mk - Ψ X x mk| ≤ δ

theorem FDiff.refl (Φ : FHG.MPot) : FDiff 0 Φ Φ := by intro x mk z T _; simp
theorem FDiff.symm (h : FDiff a Φ Ψ) : FDiff a Ψ Φ := by
  intro x mk z T k
  simpa only [abs_sub_comm] using h x mk z T k
theorem FDiff.trans (h : FDiff a Φ Ψ) (k : FDiff b Ψ Υ) : FDiff (a+b) Φ Υ := by
  intro x mk z T p
  refine le_trans ?_ (add_le_add (h x mk z T p) (k x mk z T p))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
theorem FDiff.mono (h : FDiff a Φ Ψ) (k : a ≤ b) : FDiff b Φ Ψ :=
  fun x mk z T p => (h x mk z T p).trans k

theorem step [Item3] (hF : F.Ok) (hr : 0 < q.R₀) (h : FHGR.C17 M F q C μ i y g) :
    FDiff (payment C F.νt (Rj F q i)) (M.pref F q μ (i+1) y g) (M.pref F q μ i y g) := by
  obtain ⟨B,p,r⟩ := h
  have e : ∀ X, 0 ≤ B X := fun X => (abs_nonneg _).trans (p X ⟨fun _ => .e,[]⟩ [])
  have l := LocalBound.of_weighted e r
  have u := Rj_pos hF hr i
  intro x mk z T a
  exact (Finset.sum_le_sum fun X _ => p X x mk).trans ((l.2 z T a).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      (Real.exp_pos _).le))

theorem steps [FHGR.U.Item3] (hF : F.Ok) (hr : 0 < q.R₀)
    (h : ∀ i, j ≤ i → i < J → FHGR.C17 M F q C μ i y g) (n) (hn : j+n ≤ J) :
    FDiff (∑ k ∈ Finset.range n, payment C F.νt (Rj F q j * F.rh^k))
      (M.pref F q μ (j+n) y g) (M.pref F q μ j y g) := by
  induction n with
  | zero => simpa using FDiff.refl (M.pref F q μ j y g)
  | succ n ih =>
    rw [Finset.sum_range_succ,add_comm (∑ k ∈ Finset.range n,_),
      show Rj F q j * F.rh^n = Rj F q (j+n) by unfold FHG.Rj;rw [pow_add,mul_assoc]]
    exact (step hF hr (h (j+n) (by omega) (by omega))).trans (ih (by omega))

theorem tails [FHGR.U.Item3] (C : ℝ) (hF : Adm3 F) (hm : 0 ≤ m) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : Par) (M : Model) (μ g : ℝ) (y : FHG.Fld) (j : ℕ),
      0 < q.R₀ → stop F q u ≤ j →
      (∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C μ i y g) →
      FDiff (u^(-m)/3) (M.pref F q μ j y g) (M.pref F q μ (stop F q u) y g) := by
  filter_upwards [series C hF.s.1 hF.s.2.1 hF.s.2.2.2.2.1 hm] with u su
  intro q M μ g y j hr sj h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le sj
  subst j
  refine (FH.Y7.steps hF.ok hr (fun i a b => h i b ((stop_iff hF.ok hr).mp a)) n le_rfl).mono ?_
  exact su _ (stop_large hF.ok hr u).le _

#print axioms tails
end FH.Y7
