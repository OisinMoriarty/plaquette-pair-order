/-
H.8(a). Contraction bounds uniform in the label set, including a
partition-independent bound for centered mixed contractions.
-/
import FH.C86Z_Shift

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X T : Type} [Fintype α] {A : Jet α}

/-- A unit coordinate recovers the original coefficient in the chosen slot. -/
theorem probe_single (a : α) (i : Fin 4) (u : Slot α) (hi : u i = none) :
    probe (fun b => if b = a then 1 else 0) i A u = A (update u i (some a)) := by
  simp [probe, hi, ite_mul]

/-- The sum over blank words and inserted labels uses each occupied word
at most once, even when two distinct slots carry the same label. -/
private theorem fill_inj (i : Fin 4) :
    Set.InjOn (fun p : Slot α × α => update p.1 i (some p.2))
      (↑((Finset.univ.filter fun u : Slot α => u i = none) ×ˢ (Finset.univ : Finset α))) := by
  rintro ⟨u,a⟩ hu ⟨w,b⟩ hw h
  change update u i (some a) = update w i (some b) at h
  have hu' : u i = none := (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
  have hw' : w i = none := (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2
  have e : a = b := by simpa using congrFun h i
  refine Prod.ext ?_ e
  funext j
  by_cases hj : j = i
  · subst j
    exact hu'.trans hw'.symm
  · simpa [hj] using congrFun h j

theorem mass_probe {p : α → ℂ} {M : ℝ} (hn : 0 ≤ M) (hp : ∀ a, ‖p a‖ ≤ M)
    (i : Fin 4) (A : Jet α) : Jet.mass (probe p i A) ≤ M * Jet.mass A := by
  let U := Finset.univ.filter fun u : Slot α => u i = none
  let f := fun p : Slot α × α => update p.1 i (some p.2)
  let S := U ×ˢ (Finset.univ : Finset α)
  have he : Jet.mass (probe p i A) =
      ∑ u ∈ U, ‖∑ a, p a * A (update u i (some a))‖ := by
    unfold Jet.mass U
    rw [Finset.sum_filter]
    simp [probe, apply_ite norm]
  rw [he]
  calc
    _ ≤ ∑ p ∈ S, M * ‖A (f p)‖ := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hp a) (norm_nonneg _)
    _ = ∑ u ∈ S.image f, M * ‖A u‖ := (Finset.sum_image (f := fun u => M * ‖A u‖) (fill_inj i)).symm
    _ ≤ M * Jet.mass A := by
      unfold Jet.mass
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => mul_nonneg hn (norm_nonneg _)

theorem mass_probes {p : Fin 4 → α → ℂ} {M : ℝ} (hn : 0 ≤ M) (hp : ∀ i a, ‖p i a‖ ≤ M)
    (s : List (Fin 4)) (A : Jet α) : Jet.mass (probes p A s) ≤ M ^ s.length * Jet.mass A := by
  induction s with
  | nil => simp [probes]
  | cons i s ih =>
    rw [probes, List.length_cons, pow_succ', mul_assoc]
    exact (mass_probe hn (hp i) i _).trans (mul_le_mul_of_nonneg_left ih hn)

/-- Bound by any chosen centered representative of each test function. -/
theorem centered_bound [Fintype X] [Fintype T] {v : T → X → α}
    (h : ∀ t, ZeroSum (v t) A) (p : Fin 4 → α → ℂ) (w : Fin 4 → T → ℂ)
    {M : ℝ} (hn : 0 ≤ M) (hp : ∀ i a, ‖translate v (p i) (w i) a‖ ≤ M)
    (s : List (Fin 4)) (u : Slot α) : ‖probes p A s u‖ ≤ M ^ s.length * Jet.mass A := by
  rw [← probes_translate h p w s]
  exact (Jet.le_mass _ _).trans (mass_probes hn hp s A)

#print axioms probe_single
#print axioms mass_probe
#print axioms mass_probes
#print axioms centered_bound
end FH.C86Z
