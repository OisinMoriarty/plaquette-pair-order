/-
The bare connected item 1.  Ordinary events may have repeated times
under distinct labels.  A separate specialization uses the finite sets of
times from HR.H_12.  Count moments are only for integrability, never
multiplied into the bare constant 4.
-/
import FH.J86S_H19First

open MeasureTheory Filter FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {ι : Type*}

structure Events (Q : HR.Path L) (ι : Type*) where
  labels : Index Q → Q.Ω → Finset ι
  time : Index Q → Q.Ω → ι → ℝ
  u : Index Q → Q.Ω → ι → ℝ

namespace Events

variable (E : Events Q ι) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)

/-- Sum against dK for a given history and link-cell. -/
def square (z : Index Q) (ω : Q.Ω) : ℝ :=
  ∑ s ∈ E.labels z ω, Rmid Q f d z.1 z.2 (E.time z ω s) ω ^ 2

/-- The diagonal second derivative of the ordinary current weights. -/
def bare (z : Index Q) (ω : Q.Ω) : ℝ :=
  ∑ s ∈ E.labels z ω, E.u z ω s ^ 2 * Rmid Q f d z.1 z.2 (E.time z ω s) ω ^ 2

def A : ℝ := ∑ z, ∫ ω, E.square f d z ω ∂Q.ℙ

def bareTotal : ℝ := ∑ z, ∫ ω, E.bare f d z ω ∂Q.ℙ

def Bounded : Prop :=
  ∀ z, ∀ᵐ ω ∂Q.ℙ, ∀ s ∈ E.labels z ω, |E.u z ω s| ≤ 2

theorem square_nn (z : Index Q) (ω : Q.Ω) : 0 ≤ E.square f d z ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem A_nn : 0 ≤ E.A f d :=
  Finset.sum_nonneg fun z _ => integral_nonneg (E.square_nn f d z)

theorem bare_nn (z : Index Q) (ω : Q.Ω) : 0 ≤ E.bare f d z ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pathwise (h : E.Bounded) (z : Index Q) :
    ∀ᵐ ω ∂Q.ℙ, E.bare f d z ω ≤ 4 * E.square f d z ω := by
  filter_upwards [h z] with ω hw
  unfold square bare
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hw s hs) 2
  rwa [sq_abs, show (2:ℝ)^2 = 4 by norm_num] at hsq

/-- The sharp coefficient at the integrated level. -/
theorem bare_le (h : E.Bounded)
    (ha : ∀ z, Integrable (E.square f d z) Q.ℙ)
    (hm : ∀ z, AEStronglyMeasurable (E.bare f d z) Q.ℙ) :
    (∀ z, Integrable (E.bare f d z) Q.ℙ) ∧ E.bareTotal f d ≤ 4 * E.A f d := by
  have hi : ∀ z, Integrable (E.bare f d z) Q.ℙ := by
    intro z
    apply ((ha z).const_mul 4).mono' (hm z)
    filter_upwards [E.pathwise f d h z] with ω hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (E.bare_nn f d z ω)]
  refine ⟨hi, ?_⟩
  unfold bareTotal A
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← integral_const_mul]
  exact integral_mono_ae (hi z) ((ha z).const_mul 4) (E.pathwise f d h z)

/-- Finite-volume cap for integrability only.  It may depend on L and d. -/
def cap (U : ℝ) (i : Link L) : ℝ :=
  (∑ x, |f i x| * U) + |d i|

theorem mid_cap (z : Index Q) (t : ℝ) (ω : Q.Ω) {U : ℝ}
    (hb : ∀ x, |(Q.B x z.2 t ω + Q.Bl x z.2 t ω)/2| ≤ U) :
    |Rmid Q f d z.1 z.2 t ω| ≤ cap f d U z.1 := by
  unfold Rmid cap
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

/-- Counts in L¹ suffice for integrability at fixed volume, with no
independence between event times and the sampled field. -/
theorem square_int {U : ℝ}
    (hm : ∀ z, AEStronglyMeasurable (E.square f d z) Q.ℙ)
    (hk : ∀ z : Index Q, Integrable (Q.inc Q.K z.1 z.2 0 1) Q.ℙ)
    (hc : ∀ z, ∀ᵐ ω ∂Q.ℙ, ((E.labels z ω).card : ℝ) ≤ Q.inc Q.K z.1 z.2 0 1 ω)
    (hb : ∀ z, ∀ᵐ ω ∂Q.ℙ, ∀ s ∈ E.labels z ω, ∀ x,
      |(Q.B x z.2 (E.time z ω s) ω + Q.Bl x z.2 (E.time z ω s) ω)/2| ≤ U) :
    ∀ z, Integrable (E.square f d z) Q.ℙ := by
  intro z
  apply ((hk z).mul_const (cap f d U z.1 ^ 2)).mono' (hm z)
  filter_upwards [hc z,hb z] with ω hw hu
  rw [Real.norm_eq_abs, abs_of_nonneg (E.square_nn f d z ω)]
  calc
    E.square f d z ω ≤ ∑ _s ∈ E.labels z ω, cap f d U z.1 ^ 2 := by
        refine Finset.sum_le_sum fun s hs => ?_
        have h := pow_le_pow_left₀ (abs_nonneg _)
          (mid_cap f d z (E.time z ω s) ω (hu s hs)) 2
        rwa [sq_abs] at h
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-- The convention with a finite set of event times for each link and
cell. It is appropriate when same-time occurrences have already been
combined or do not occur. -/
def ofTimes (Q : HR.Path L) (ev : Link L → ℕ → Q.Ω → Finset ℝ)
    (u : Index Q → Q.Ω → ℝ → ℝ) : Events Q ℝ where
  labels z := ev z.1 z.2
  time _ _ t := t
  u := u

theorem A_ofTimes (ev : Link L → ℕ → Q.Ω → Finset ℝ) (u : Index Q → Q.Ω → ℝ → ℝ) :
    (ofTimes Q ev u).A f d = ∑ i, ∑ k ∈ Finset.range Q.J,
      ∫ ω, ∑ t ∈ ev i k ω, (Rmid Q f d i k t ω)^2 ∂Q.ℙ := by
  unfold A
  rw [Fintype.sum_prod_type (fun z : Index Q => ∫ ω, (ofTimes Q ev u).square f d z ω ∂Q.ℙ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range
    (fun k => ∫ ω, ∑ t ∈ ev i k ω, (Rmid Q f d i k t ω)^2 ∂Q.ℙ) Q.J

end Events
end FH.J86S

#print axioms FH.J86S.Events.square_nn
#print axioms FH.J86S.Events.A_nn
#print axioms FH.J86S.Events.bare_nn
#print axioms FH.J86S.Events.pathwise
#print axioms FH.J86S.Events.bare_le
#print axioms FH.J86S.Events.mid_cap
#print axioms FH.J86S.Events.square_int
#print axioms FH.J86S.Events.A_ofTimes
