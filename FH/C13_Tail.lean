/-
The tails of the two prefixes may be different lengths. Charge each in its own field, after the common window.
-/
import FH.C13_Common
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

theorem Delta.refl (Φ : FHG.MPot) : Delta 0 Φ Φ :=
  ⟨fun _ => 0,⟨fun _ => le_rfl,fun _ _ _ => by simp⟩,fun _ _ _ _ => by simp⟩

theorem step [FHGR.U.Item3] (hF : F.Ok) (hr : 0 < q.R₀) (h : FHGR.C17 M F q C μ i y g) :
    Delta (payment C F.νt (Rj F q i)) (M.pref F q μ (i+1) y g) (M.pref F q μ i y g) := by
  obtain ⟨B,p,r⟩ := h
  have e : ∀ X, 0 ≤ B X := fun X => (abs_nonneg _).trans (p X ⟨fun _ => .e,[]⟩ [])
  have l := LocalBound.of_weighted e r
  have b := Rj_pos hF hr i
  exact Delta.mono ⟨B,l,fun _ _ _ _ => p _ _ _⟩
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      (Real.exp_pos _).le)

theorem steps [FHGR.U.Item3] (hF : F.Ok) (hr : 0 < q.R₀)
    (h : ∀ i, j ≤ i → i < J → FHGR.C17 M F q C μ i y g) (n) (hn : j+n ≤ J) :
    Delta (∑ k ∈ Finset.range n, payment C F.νt (Rj F q j * F.rh^k))
      (M.pref F q μ (j+n) y g) (M.pref F q μ j y g) := by
  induction n with
  | zero => simpa using Delta.refl (M.pref F q μ j y g)
  | succ n ih =>
    rw [Finset.sum_range_succ,add_comm (∑ k ∈ Finset.range n,_),
      show Rj F q j * F.rh^n = Rj F q (j+n) by rw [Rj,Rj,pow_add,mul_assoc]]
    exact (step hF hr (h (j+n) (by omega) (by omega))).trans (ih (by omega))

theorem tails [FHGR.U.Item3] (C : ℝ) (hF : Adm3 F) (hm : 0 ≤ m) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : Par) (M : Model) (μ g : ℝ) (y : FHG.Fld) (j : ℕ),
      0 < q.R₀ → stop F q u ≤ j →
      (∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C μ i y g) →
      Delta (u^(-m)/3) (M.pref F q μ j y g) (M.pref F q μ (stop F q u) y g) := by
  filter_upwards [series C hF.s.1 hF.s.2.1 hF.s.2.2.2.2.1 hm] with u su
  intro q M μ g y j hr sj h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le sj
  subst j
  refine (steps hF.ok hr (fun i a b => h i b ((stop_iff hF.ok hr).mp a)) n le_rfl).mono ?_
  exact su _ (stop_large hF.ok hr u).le _

#print axioms tails
end FH.C13
