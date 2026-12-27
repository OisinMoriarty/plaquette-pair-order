/-
Adapters for the finite W13 mixed derivative jet. Jump bins are summed
as distinct slots. Density jets may be taken separately for each tested
time pair, so their mass is never summed over evaluation times.
-/
import FH.J86E_Local
import FH.W13_Mass

open FH.HI FH.W13
noncomputable section
namespace FH.J86.E

variable {Λ ι : Type}

/-- Current slots in the four-derivative expansion of H.13. -/
def aaSlot (r : Λ × Λ) : Slot Λ := ![some r.1, none, some r.2, none]

/-- Density slots in the same expansion. -/
def vvSlot (r : Λ × Λ) : Slot Λ := ![none, some r.1, none, some r.2]

/-- The l-slot of the third derivative in H.12. -/
def lSlot (r : Λ) : Slot Λ := ![some r, none, none, none]

theorem aaSlot_injective : Function.Injective (aaSlot (Λ := Λ)) := by
  intro u v h
  exact Prod.ext (Option.some.inj (congrFun h 0)) (Option.some.inj (congrFun h 2))

theorem vvSlot_injective : Function.Injective (vvSlot (Λ := Λ)) := by
  intro u v h
  exact Prod.ext (Option.some.inj (congrFun h 1)) (Option.some.inj (congrFun h 3))

theorem lSlot_injective : Function.Injective (lSlot (Λ := Λ)) := by
  intro u v h
  exact Option.some.inj (congrFun h 0)

variable [Fintype Λ]

theorem select_slots (Φ : Jet Λ) (s : Finset ι) (r : ι → Slot Λ) (hr : Set.InjOn r s) :
    ∑ t ∈ s, ‖Φ (r t)‖ ≤ Jet.mass Φ := by
  classical
  rw [← Finset.sum_image (f := fun u => ‖Φ u‖) hr]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

omit [Fintype Λ] in
theorem selected_nonzero {Φ : Jet Λ} {s : Finset ι} {r : ι → Slot Λ}
    (h : 0 < ∑ t ∈ s, ‖Φ (r t)‖) : ∃ t ∈ s, Φ (r t) ≠ 0 := by
  by_contra! hz
  have ht : ∑ t ∈ s, ‖Φ (r t)‖ = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hz t ht, norm_zero]
  exact h.ne ht.symm

variable {L J : ℕ} [NeZero L] {α γ : Type*} {B : Book L J α} {R : Book L J γ}
  {A D : ℝ} {f : Link L → HI.Site L → ℝ} {U : Shifts J}
  {k l : Fin J} {i j : Link L}

def vvCoeff (Φ : Jet Λ) (xlab ylab : HI.Site L → Λ) : Density L ℂ :=
  fun x y => Φ (vvSlot (xlab x, ylab y))

/-- This ceiling concerns the jet tested at a particular density sample.
It may be uniform in the sample without paying for all samples at once. -/
theorem VV.of_jet {a : α} (Φ : Jet Λ) (xlab ylab : HI.Site L → Λ)
    (hm : Jet.mass Φ ≤ A * B.mass a)
    (hl : ∀ y, ZeroLeg fun x => vvCoeff Φ xlab ylab x y)
    (hr : ∀ x, ZeroLeg (vvCoeff Φ xlab ylab x))
    (hs : ∀ x y, vvCoeff Φ xlab ylab x y ≠ 0 → (x,k) ∈ B.X a ∧ (y,l) ∈ B.X a) :
    VV B A a k l (vvCoeff Φ xlab ylab) :=
  VV.of_legs hl hr hs (fun x y => (Jet.le_mass Φ (vvSlot (xlab x, ylab y))).trans hm)

/-- Each selected mixed coefficient is used once. It is permitted that
the two physical jump labels within a coefficient coincide. -/
theorem AACorr.of_jet {a : γ} (Φ : Jet Λ) (s : Finset ι) (r : ι → Λ × Λ)
    (hr : Set.InjOn r s) (hm : Jet.mass Φ ≤ D * R.mass a)
    (hs : ∀ t ∈ s, Φ (aaSlot (r t)) ≠ 0 → touches R a k i ∧ touches R a l j)
    (v : ι → ℂ) (hv : ∀ t ∈ s, Sample B f A U k l i j (v t)) :
    AACorr R D a B f A U k l i j (∑ t ∈ s, Φ (aaSlot (r t)) * v t) := by
  have hin : Set.InjOn (fun t => aaSlot (r t)) s :=
    fun _ hx _ hy he => hr hx hy (aaSlot_injective he)
  refine ⟨_, Packet.finite s (fun t => Φ (aaSlot (r t))) v hv, (select_slots Φ s _ hin).trans hm, ?_⟩
  intro hp
  obtain ⟨t, ht, hn⟩ := selected_nonzero (Φ := Φ) (r := fun t => aaSlot (r t)) hp
  exact hs t ht hn

theorem LCorr.of_jet {a : γ} (Φ : Jet Λ) (s : Finset ι) (r : ι → Λ)
    (hr : Set.InjOn r s) (hm : Jet.mass Φ ≤ D * R.mass a)
    (hs : ∀ t ∈ s, Φ (lSlot (r t)) ≠ 0 → touches R a k i)
    (v : ι → ℂ) (hv : ∀ t ∈ s, Sample B f A U k k i i (v t)) :
    LCorr R D a B f A U k i (∑ t ∈ s, Φ (lSlot (r t)) * v t) := by
  have hin : Set.InjOn (fun t => lSlot (r t)) s :=
    fun _ hx _ hy he => hr hx hy (lSlot_injective he)
  refine ⟨_, Packet.finite s (fun t => Φ (lSlot (r t))) v hv, (select_slots Φ s _ hin).trans hm, ?_⟩
  intro hp
  obtain ⟨t, ht, hn⟩ := selected_nonzero (Φ := Φ) (r := fun t => lSlot (r t)) hp
  exact hs t ht hn

/-- With a second derivative divided by 2! in the supplied jet norm,
the conversion to its unweighted ceiling costs 2. -/
theorem derivative_two {m b : ℝ} (h : m / (Nat.factorial 2 : ℝ) ≤ b) : m ≤ 2 * b := by
  norm_num [Nat.factorial] at h
  linarith

end FH.J86.E

#print axioms FH.J86.E.aaSlot_injective
#print axioms FH.J86.E.vvSlot_injective
#print axioms FH.J86.E.lSlot_injective
#print axioms FH.J86.E.select_slots
#print axioms FH.J86.E.selected_nonzero
#print axioms FH.J86.E.VV.of_jet
#print axioms FH.J86.E.AACorr.of_jet
#print axioms FH.J86.E.LCorr.of_jet
#print axioms FH.J86.E.derivative_two
