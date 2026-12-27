/-
H.8(a). Split the actual four-slot convolution along one specified leg.
The label type can include arbitrary additional probes. Repeated labels use
distinct slots. Sites are summed only in the specified slot.
-/
import FH.W13_Mass

noncomputable section
namespace FH.C86Z
open Classical Function FH.W13 FH.W13.Slot

variable {α X : Type}

/-- Keep the slots selected by `S`. -/
def keep (u : Slot α) (S : Finset (Fin 4)) : Slot α :=
  fun i => if i ∈ S then u i else none

/-- Keep the complementary slots. -/
def rest (u : Slot α) (S : Finset (Fin 4)) : Slot α :=
  fun i => if i ∈ S then none else u i

theorem keep_supp {u : Slot α} {S : Finset (Fin 4)} (h : S ⊆ supp u) :
    supp (keep u S) = S := by
  ext i
  by_cases hi : i ∈ S
  · simp [keep, hi, mem_supp.mp (h hi)]
  · simp [keep, hi]

theorem split_good (u : Slot α) (S : Finset (Fin 4)) :
    sep (keep u S) (rest u S) ∧ Slot.merge (keep u S) (rest u S) = u := by
  constructor
  · intro i
    by_cases h : i ∈ S <;> simp [keep, rest, h]
  · funext i
    by_cases h : i ∈ S <;> simp [Slot.merge, keep, rest, h]

theorem split_back {a b : Slot α} (h : sep a b) :
    (keep (Slot.merge a b) (supp a), rest (Slot.merge a b) (supp a)) = (a,b) := by
  apply Prod.ext <;> funext i <;> dsimp only
  all_goals
    by_cases hi : a i = none
    · simp [keep, rest, hi, Slot.merge]
    · have hb := (h i).resolve_left hi
      simp [keep, rest, hi, hb, Slot.merge]

theorem supp_update (u : Slot α) (i : Fin 4) (a : α) :
    supp (update u i (some a)) = insert i (supp u) := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

section convolution
variable [Fintype α]

/-- At a fixed labelled slot tuple the product has one term per
subset of occupied slots, independently of α. -/
theorem mul_splits (A B : Jet α) (w : Slot α) :
    (A * B) w = ∑ S ∈ (supp w).powerset, A (keep w S) * B (rest w S) := by
  have grid : (A * B) w =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Slot α × Slot α => sep p.1 p.2 ∧ Slot.merge p.1 p.2 = w), A p.1 * B p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    rfl
  rw [grid]
  symm
  refine Finset.sum_bij (fun S _ => (keep w S, rest w S)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S _
    exact Finset.mem_filter.mpr ⟨by simp, split_good _ _⟩
  · intro S hS T hT h
    exact (keep_supp (Finset.mem_powerset.mp hS)).symm.trans
      ((congrArg Slot.supp (congrArg Prod.fst h)).trans (keep_supp (Finset.mem_powerset.mp hT)))
  · rintro ⟨a,b⟩ hab
    obtain ⟨_, h, hw⟩ := Finset.mem_filter.mp hab
    change Slot.merge a b = w at hw
    subst w
    exact ⟨supp a, Finset.mem_powerset.mpr (by rw [supp_merge]; exact Finset.subset_union_left),
      split_back h⟩

/-- One labelled product rule, without any averaging over the other labels. -/
theorem mul_leg (A B : Jet α) (u : Slot α) (i : Fin 4) (hi : u i = none) (a : α) :
    (A * B) (update u i (some a)) =
      ∑ S ∈ (supp u).powerset,
        (A (keep u S) * B (update (rest u S) i (some a)) +
         A (update (keep u S) i (some a)) * B (rest u S)) := by
  have hn : i ∉ supp u := by simp [hi]
  rw [mul_splits, supp_update, Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnS : i ∉ S := fun h => hn (Finset.mem_powerset.mp hS h)
  have h1 : keep (update u i (some a)) S = keep u S := by
    funext j
    by_cases h : j = i <;> simp [keep, h, hnS]
  have h2 : rest (update u i (some a)) S = update (rest u S) i (some a) := by
    funext j
    by_cases h : j = i
    · subst j; simp [rest, hnS]
    · simp [rest, h]
  have h3 : keep (update u i (some a)) (insert i S) = update (keep u S) i (some a) := by
    funext j
    by_cases h : j = i
    · subst j; simp [keep]
    · simp [keep, h]
  have h4 : rest (update u i (some a)) (insert i S) = rest u S := by
    funext j
    by_cases h : j = i <;> simp [rest, h, hi]
  rw [h1, h2, h3, h4]

end convolution

variable [Fintype X]

/-- The charge `q` of one density direction. The label `v x` fixes a
time or a bin and varies only the site `x`. Other entries of `u` remain
fixed, including occupied slots carrying copies of the same label. -/
def Cov (v : X → α) (q : ℂ) (A : Jet α) : Prop :=
  ∀ (u : Slot α) (i : Fin 4), u i = none →
    ∑ x, A (update u i (some (v x))) = q * A u

/-- Zero sum in each individual density leg. -/
abbrev ZeroSum (v : X → α) (A : Jet α) : Prop := Cov v 0 A

variable {v : X → α} {q r : ℂ} {A B : Jet α}

theorem Cov.mul [Fintype α] (ha : Cov v q A) (hb : Cov v r B) :
    Cov v (q + r) (A * B) := by
  intro u i hi
  simp only [mul_leg A B u i hi]
  rw [Finset.sum_comm, mul_splits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hk : keep u S i = none := by simp [keep, hi]
  have hr : rest u S i = none := by simp [rest, hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha _ _ hk, hb _ _ hr]
  ring

theorem ZeroSum.mul [Fintype α] (ha : ZeroSum v A) (hb : ZeroSum v B) :
    ZeroSum v (A * B) := by
  simpa only [zero_add] using Cov.mul ha hb

/-- Specify an arbitrary occupied subset, the complete labelling and
the density position. No permutation or summation over other slots. -/
theorem ZeroSum.leg (ha : ZeroSum v A) (u : Slot α) (i : Fin 4) :
    ∑ x, A (update u i (some (v x))) = 0 := by
  simpa using ha (update u i none) i (by simp)

theorem ZeroSum.subset (ha : ZeroSum v A) (S : Finset (Fin 4))
    (a : Fin 4 → α) (i : Fin 4) (hi : i ∈ S) :
    ∑ x, A (fun j => if j ∈ S then some (if j = i then v x else a j) else none) = 0 := by
  rw [← ha.leg (fun j => if j ∈ S then some (a j) else none) i]
  refine Finset.sum_congr rfl fun x _ => congrArg A ?_
  funext j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

#print axioms keep_supp
#print axioms split_good
#print axioms split_back
#print axioms supp_update
#print axioms mul_splits
#print axioms mul_leg
#print axioms Cov.mul
#print axioms ZeroSum.mul
#print axioms ZeroSum.leg
#print axioms ZeroSum.subset
end FH.C86Z
