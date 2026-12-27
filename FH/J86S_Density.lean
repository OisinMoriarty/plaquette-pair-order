/-
The deterministic samples in H19 are populated from the common
J86E density packet. This supplies the actual H20 pathwise and slice
bounds. The sampled second derivative itself is external.
-/
import FH.J86S_H19
import FH.J86E_Local

open MeasureTheory FH.HI FH.HR FH.Q84M FH.J86
noncomputable section
namespace FH.J86S

variable {α : Type*} {L : ℕ} [NeZero L] {Q : HR.Path L}
   {B : J86.Book L Q.J α} {f : Link L → HI.Site L → ℝ} {d w : Link L → ℝ}
   {A C δ H R V : ℝ} {W : J86.E.Shifts Q.J}

/-- The correction at a prescribed deterministic sample may be the
real part of a complex-valued kernel. -/
structure DensityMoment (Q : HR.Path L) (f : Link L → HI.Site L → ℝ)
    (d w : Link L → ℝ) (R : ℝ) where
  t : Index Q → ℝ
  ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1
  vv : Index Q → Q.Ω → ℂ
  e : Index Q → ℝ
  residual : ∑ z, e z ≤ R * (Nn L * Q.J)
  meas : ∀ z, AEStronglyMeasurable (fun ω => Rt Q f d z.1 z.2 (t z) ω ^ 2) Q.ℙ
  int : ∀ z, Integrable (fun ω => Rt Q f d z.1 z.2 (t z) ω ^ 2 + (vv z ω).re) Q.ℙ
  moment : ∀ z, (∫ ω, Rt Q f d z.1 z.2 (t z) ω ^ 2 + (vv z ω).re ∂Q.ℙ) - w z.1 ≤ e z

/-- V bounds the number of time shifts. Use V=1 for same-cell sampling
and V=3 for the two neighbors, even if fewer shifts are distinct. -/
def sampleC (V A C : ℝ) := V * J86.E.c20 A C

theorem sampleC_nonneg (hV : 0 ≤ V) (hA : 0 ≤ A) (C : ℝ) : 0 ≤ sampleC V A C := by
  unfold sampleC J86.E.c20
  positivity

namespace DensityMoment

/-- The second density derivative is a packet of total variation at
most one over admissible full-kernel samples, each already containing
the deterministic coefficient normalization A in its local bounds. -/
def Admitted (h : DensityMoment Q f d w R) (B : J86.Book L Q.J α)
    (A : ℝ) (W : J86.E.Shifts Q.J) : Prop :=
  ∀ z, ∀ᵐ ω ∂Q.ℙ, J86.E.Packet
    (J86.E.Sample B f A W z.2 z.2 z.1 z.1) 1 (h.vv z ω)

/-- E.Sample.finite and E.Sample.series are both accepted. -/
def first (h : DensityMoment Q f d w R)
    (data : J86.E.Data B f A C δ) (hw : (W.card : ℝ) ≤ V)
    (hd : h.Admitted B A W) (h18 : ∀ k : Fin Q.J, H18Cell Q f d k H)
    (h0 : 0 ≤ ∑ i, w i) :
    FirstData Q f d w H (sampleC V A C) R δ where
  q := J86.E.halo W (J86.E.fullTable B f A)
  e := h.e
  sample := {
    t := h.t
    ht := h.ht
    vv := fun z ω => (h.vv z ω).re
    meas := h.meas
    int := h.int
    h20 := by
      intro z
      filter_upwards [hd z] with ω hω
      have hu := hω.diag data
      rw [mul_one] at hu
      exact (Complex.abs_re_le_norm _).trans hu
    moment := h.moment }
  h18 := h18
  h20 := by
    intro k
    have hN : 0 ≤ Nn L := by unfold Nn; positivity
    have hc : 0 ≤ J86.E.c20 A C := by
      have hA := data.mass
      unfold J86.E.c20
      positivity
    refine (data.slice.halo_sum W k).trans ?_
    refine (mul_le_mul_of_nonneg_right hw
      (mul_nonneg (mul_nonneg hc data.small) hN)).trans ?_
    unfold sampleC
    exact le_of_eq (by ring)
  residual := h.residual
  nonneg := h0

end DensityMoment
end FH.J86S
#print axioms FH.J86S.sampleC_nonneg
#print axioms FH.J86S.DensityMoment.first
