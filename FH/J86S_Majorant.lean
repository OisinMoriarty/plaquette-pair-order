/-
H19 at a fixed point.  Construct an outer square-integrable majorant
from one deterministic sample per link and cell.  No time integration,
sampling grid or measurability of an uncountable supremum is needed.
The corrected second moment and the simultaneous H18 oscillation are inputs.
-/
import FH.Q84M_H18

open MeasureTheory Filter Topology FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}

/-- Positively oriented link and rescaled time cell. -/
abbrev Index (Q : HR.Path L) := Link L × Fin Q.J

/-- A bound holds outside one null set, for all links, cells and times.
Its square, not just its expectation, is available for later products. -/
structure Control (Q : HR.Path L) (f : Link L → HI.Site L → ℝ)
    (d : Link L → ℝ) (g : Index Q → Q.Ω → ℝ) : Prop where
  nn : ∀ z ω, 0 ≤ g z ω
  int : ∀ z, Integrable (fun ω => g z ω ^ 2) Q.ℙ
  dom : ∀ᵐ ω ∂Q.ℙ, ∀ (z : Index Q) (s : ℝ),
    0 ≤ s → s ≤ 1 → |Rt Q f d z.1 z.2 s ω| ≤ g z ω

/-- B in CovItems, using the selected majorants. -/
def budget (Q : HR.Path L) (g : Index Q → Q.Ω → ℝ) : ℝ :=
  ∑ z : Index Q, ∫ ω, g z ω ^ 2 ∂Q.ℙ

/-- Numerical L² bounds for use with HR.Path.SupL2. -/
def radius (Q : HR.Path L) (g : Index Q → Q.Ω → ℝ) (z : Index Q) : ℝ :=
  Real.sqrt (∫ ω, g z ω ^ 2 ∂Q.ℙ)

variable {g : Index Q → Q.Ω → ℝ}

theorem budget_nonneg (Q : HR.Path L) (g : Index Q → Q.Ω → ℝ) :
    0 ≤ budget Q g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem sum_radius_sq (Q : HR.Path L) (g : Index Q → Q.Ω → ℝ) :
    ∑ z, radius Q g z ^ 2 = budget Q g :=
  Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem Control.sup (h : Control Q f d g) (z : Index Q) :
    Q.SupL2 (fun s _ ω => Rt Q f d z.1 z.2 s ω) (radius Q g z) := by
  refine ⟨g z, h.int z, ?_, Real.sqrt_nonneg _, ?_⟩
  · filter_upwards [h.dom] with ω hw
    exact fun s _ hs hst ht => hw z s hs (hst.trans ht)
  · exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm.le

/-- HR.H_12 uses natural cell numbers and a range sum. -/
theorem Control.toRange (h : Control Q f d g) :
    ∃ S : Link L → ℕ → ℝ, (∀ i, ∀ k < Q.J, 0 ≤ S i k ∧
      Q.SupL2 (fun s _ ω => Rt Q f d i k s ω) (S i k)) ∧
      ∑ i, ∑ k ∈ Finset.range Q.J, S i k ^ 2 = budget Q g := by
  let S : Link L → ℕ → ℝ := fun i k => if hk : k < Q.J then radius Q g (i, ⟨k,hk⟩) else 0
  refine ⟨S, ?_, ?_⟩
  · intro i k hk
    dsimp only [S]
    rw [dif_pos hk]
    exact ⟨Real.sqrt_nonneg _, h.sup (i, ⟨k,hk⟩)⟩
  · rw [← sum_radius_sq, Fintype.sum_prod_type (fun z : Index Q => radius Q g z ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k => S i k ^ 2)]
    exact Finset.sum_congr rfl fun k _ => by simp only [S, dif_pos k.isLt, Fin.eta]

/-- Only the upper side of the sampled second derivative is needed.
The integrability of the corrected identity is required explicitly.
The deterministic H20 error may have either sign in the identity. -/
theorem sampled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r v : Ω → ℝ} {w q e : ℝ}
    (hr : AEStronglyMeasurable (fun ω => r ω ^ 2) P)
    (hi : Integrable (fun ω => r ω ^ 2 + v ω) P)
    (hv : ∀ᵐ ω ∂P, |v ω| ≤ q)
    (he : (∫ ω, r ω ^ 2 + v ω ∂P) - w ≤ e) :
    Integrable (fun ω => r ω ^ 2) P ∧ (∫ ω, r ω ^ 2 ∂P) ≤ w + e + q := by
  have hi' : Integrable (fun ω => (r ω ^ 2 + v ω) + q) P :=
    hi.add (integrable_const q)
  have hb : ∀ᵐ ω ∂P, r ω ^ 2 ≤ r ω ^ 2 + v ω + q := by
    filter_upwards [hv] with ω hw
    linarith [(abs_le.mp hw).1]
  have hri : Integrable (fun ω => r ω ^ 2) P := by
    apply hi'.mono' hr
    filter_upwards [hb] with ω hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hri, (integral_mono_ae hri hi' hb).trans ?_⟩
  rw [integral_add hi (integrable_const q)]
  simp only [integral_const, measureReal_univ_eq_one, one_smul]
  linarith

omit [NeZero L] in
/-- Outer L² at every time from an arbitrary deterministic reference
time and the simultaneous oscillation.  The bound is on the square. -/
theorem from_osc {r : ℝ → Q.Ω → ℝ} {t b : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : Integrable (fun ω => r t ω ^ 2) Q.ℙ)
    (ho : Q.SupL2 (fun s u ω => r u ω - r s ω) b) :
    ∃ v : Q.Ω → ℝ, (∀ ω, 0 ≤ v ω) ∧ Integrable (fun ω => v ω ^ 2) Q.ℙ ∧
      (∀ᵐ ω ∂Q.ℙ, ∀ s, 0 ≤ s → s ≤ 1 → |r s ω| ≤ v ω) ∧
      (∫ ω, v ω ^ 2 ∂Q.ℙ) ≤ 2 * ((∫ ω, r t ω ^ 2 ∂Q.ℙ) + b ^ 2) := by
  obtain ⟨h, hi, hd, -, he⟩ := ho
  let U : Q.Ω → ℝ := fun ω => 2 * (r t ω ^ 2 + h ω ^ 2)
  have hU : ∀ ω, 0 ≤ U ω := fun ω => by unfold U; positivity
  have hsq : (fun ω => Real.sqrt (U ω) ^ 2) = U :=
    funext fun ω => Real.sq_sqrt (hU ω)
  refine ⟨fun ω => Real.sqrt (U ω), fun _ => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [hsq]
    exact (hr.add hi).const_mul 2
  · filter_upwards [hd] with ω hw
    intro s hs hs'
    have hd' : |r s ω - r t ω| ≤ h ω := by
      rcases le_total t s with hts | hst
      · exact hw _ _ ht hts hs'
      · rw [abs_sub_comm]
        exact hw _ _ hs hst ht'
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd' 2
    rw [sq_abs] at hd2
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    unfold U
    nlinarith [sq_nonneg (r s ω - 2 * r t ω)]
  · rw [hsq]
    unfold U
    rw [integral_const_mul, integral_add hr hi]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num)

/-- Fixed-point inputs.  Time can vary by label but is deterministic.
The scalar w i is the exact moment for link i.  e covers the residual
at that same deterministic time. -/
structure Samples (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (w : Link L → ℝ) (q e : Index Q → ℝ) where
  t : Index Q → ℝ
  ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1
  vv : Index Q → Q.Ω → ℝ
  meas : ∀ z, AEStronglyMeasurable (fun ω => Rt Q f d z.1 z.2 (t z) ω ^ 2) Q.ℙ
  int : ∀ z, Integrable (fun ω => Rt Q f d z.1 z.2 (t z) ω ^ 2 + vv z ω) Q.ℙ
  h20 : ∀ z, ∀ᵐ ω ∂Q.ℙ, |vv z ω| ≤ q z
  moment : ∀ z, (∫ ω, Rt Q f d z.1 z.2 (t z) ω ^ 2 + vv z ω ∂Q.ℙ) - w z.1 ≤ e z

variable {w : Link L → ℝ} {q e : Index Q → ℝ} {H : ℝ}

/-- Both H18 clauses may be supplied together.  Here only the second
is used.  Assemble the finite simultaneous event before sampling
random times. -/
theorem Samples.control [IsProbabilityMeasure Q.ℙ] (h : Samples Q f d w q e)
    (hH : 0 ≤ H) (ho : ∀ k : Fin Q.J, H18Cell Q f d k H) :
    ∃ g, Control Q f d g ∧ ∀ z : Index Q,
      (∫ ω, g z ω ^ 2 ∂Q.ℙ) ≤ 2 * (w z.1 + e z + q z + H) := by
  have h1 : ∀ z : Index Q, ∃ v : Q.Ω → ℝ, (∀ ω, 0 ≤ v ω) ∧
      Integrable (fun ω => v ω ^ 2) Q.ℙ ∧
      (∀ᵐ ω ∂Q.ℙ, ∀ s, 0 ≤ s → s ≤ 1 → |Rt Q f d z.1 z.2 s ω| ≤ v ω) ∧
      (∫ ω, v ω ^ 2 ∂Q.ℙ) ≤ 2 * (w z.1 + e z + q z + H) := by
    intro z
    obtain ⟨hi, he⟩ := sampled (r := Rt Q f d z.1 z.2 (h.t z))
      (h.meas z) (h.int z) (h.h20 z) (h.moment z)
    obtain ⟨v, h0, hv, hd, hv2⟩ := from_osc (r := Rt Q f d z.1 z.2)
      (h.ht z).1 (h.ht z).2 hi ((ho z.2).2 z.1)
    rw [Real.sq_sqrt hH] at hv2
    exact ⟨v, h0, hv, hd, hv2.trans
      (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num))⟩
  choose g h0 hi hd he using h1
  exact ⟨g, ⟨h0, hi, ae_all_iff.mpr hd⟩, he⟩

end FH.J86S
#print axioms FH.J86S.budget_nonneg
#print axioms FH.J86S.sum_radius_sq
#print axioms FH.J86S.Control.sup
#print axioms FH.J86S.Control.toRange
#print axioms FH.J86S.sampled
#print axioms FH.J86S.from_osc
#print axioms FH.J86S.Samples.control
