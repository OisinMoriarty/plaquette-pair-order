/-
Random event lists. A measurable count and enumerated times suffice,
including arbitrarily large finite counts and repeated time values.
-/
import FH.J86S_Bare

open MeasureTheory FH.HI FH.HR
noncomputable section
namespace FH.J86S

/-- Choose a finite set using a measurable countable code. In particular
the code can be n : ℕ and the set can be Finset.range n. -/
theorem random_finite_sum {Ω ι D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    {c : Ω → D} (hc : Measurable c) (s : D → Finset ι)
    {F : ι → Ω → ℝ} (hF : ∀ a, Measurable (F a)) :
    Measurable (fun ω => ∑ a ∈ s (c ω), F a ω) := by
  have h : Measurable (fun x : Ω × D => ∑ a ∈ s x.2, F a x.1) :=
    measurable_from_prod_countable_left fun d => Finset.measurable_sum (s d) fun a _ => hF a
  exact h.comp (measurable_id.prodMk hc)

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {ι : Type*}

structure JointB (Q : HR.Path L) : Prop where
  right : ∀ x (k : Fin Q.J), Measurable (fun p : ℝ × Q.Ω => Q.B x k p.1 p.2)
  left : ∀ x (k : Fin Q.J), Measurable (fun p : ℝ × Q.Ω => Q.Bl x k p.1 p.2)

theorem JointB.mid (h : JointB Q) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (z : Index Q) {t : Q.Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => Rmid Q f d z.1 z.2 (t ω) ω) := by
  unfold Rmid
  refine Measurable.sub (Finset.measurable_sum _ fun x _ => ?_) measurable_const
  have hr := (h.right x z.2).comp (ht.prodMk measurable_id)
  have hl := (h.left x z.2).comp (ht.prodMk measurable_id)
  exact measurable_const.mul ((hr.add hl).div_const 2)

theorem JointB.rt (h : JointB Q) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (z : Index Q) {t : Q.Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => Rt Q f d z.1 z.2 (t ω) ω) := by
  unfold Rt
  refine Measurable.sub (Finset.measurable_sum _ fun x _ => ?_) measurable_const
  exact measurable_const.mul ((h.right x z.2).comp (ht.prodMk measurable_id))

namespace Events
variable {D : Type*} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
  (E : Events Q ι) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)

/-- A countable code controls the label set only. The times and weights
themselves can be real-valued and can depend on the entire history. -/
theorem measurable (hB : JointB Q)
    {c : Index Q → Q.Ω → D} (hc : ∀ z, Measurable (c z))
    {s : Index Q → D → Finset ι} (hs : ∀ z ω, E.labels z ω = s z (c z ω))
    (ht : ∀ z a, Measurable (fun ω => E.time z ω a))
    (hu : ∀ z a, Measurable (fun ω => E.u z ω a)) :
    (∀ z, Measurable (E.square f d z)) ∧ (∀ z, Measurable (E.bare f d z)) := by
  constructor
  · intro z
    unfold square
    simp_rw [hs]
    exact random_finite_sum (hc z) (s z)
      (F := fun a ω => Rmid Q f d z.1 z.2 (E.time z ω a) ω ^ 2)
      fun a => (hB.mid f d z (ht z a)).pow_const 2
  · intro z
    unfold bare
    simp_rw [hs]
    exact random_finite_sum (hc z) (s z)
      (F := fun a ω => E.u z ω a ^ 2 * Rmid Q f d z.1 z.2 (E.time z ω a) ω ^ 2)
      fun a => ((hu z a).pow_const 2).mul ((hB.mid f d z (ht z a)).pow_const 2)

/-- No expectation of a supremum times a count is used here. The count
and the bounded charge version supply a finite-volume L¹ witness. -/
theorem of_enumeration (hB : JointB Q)
    {c : Index Q → Q.Ω → D} (hc : ∀ z, Measurable (c z))
    {s : Index Q → D → Finset ι} (hs : ∀ z ω, E.labels z ω = s z (c z ω))
    (ht : ∀ z a, Measurable (fun ω => E.time z ω a))
    (hu : ∀ z a, Measurable (fun ω => E.u z ω a)) (h : E.Bounded)
    (hk : ∀ z : Index Q, Integrable (Q.inc Q.K z.1 z.2 0 1) Q.ℙ)
    (hcard : ∀ z, ∀ᵐ ω ∂Q.ℙ, ((E.labels z ω).card : ℝ) ≤ Q.inc Q.K z.1 z.2 0 1 ω)
    {U : ℝ} (hb : ∀ z, ∀ᵐ ω ∂Q.ℙ, ∀ a ∈ E.labels z ω, ∀ x,
      |(Q.B x z.2 (E.time z ω a) ω + Q.Bl x z.2 (E.time z ω a) ω)/2| ≤ U) :
    (∀ z, Integrable (E.square f d z) Q.ℙ) ∧
    (∀ z, Integrable (E.bare f d z) Q.ℙ) ∧ E.bareTotal f d ≤ 4 * E.A f d := by
  obtain ⟨ha,hm⟩ := E.measurable f d hB hc hs ht hu
  have hi := E.square_int f d (fun z => (ha z).aestronglyMeasurable) hk hcard hb
  exact ⟨hi,E.bare_le f d h hi (fun z => (hm z).aestronglyMeasurable)⟩

end Events
end FH.J86S
#print axioms FH.J86S.random_finite_sum
#print axioms FH.J86S.JointB.mid
#print axioms FH.J86S.JointB.rt
#print axioms FH.J86S.Events.measurable
#print axioms FH.J86S.Events.of_enumeration
