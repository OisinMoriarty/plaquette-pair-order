/-
  D.17″, the two-cell shell around a core.
  The vertices are the mesh cells outside the central block. Only shared
  faces of two shell cells can carry a correction. A path to the origin
  keeps one coordinate in the boundary layers while lowering another.
-/
import FH.QF_Bal
import FH.QF_Grid
noncomputable section
namespace FH.C8
open FH FH.Fin FH.QF Finset
variable {n : ℕ} {u : N3}

/-- The cells of the central block in mesh coordinates. -/
def inner (n : ℕ) : Finset N3 := Fintype.piFinset fun _ => Ico 2 (n - 2)
def skin (n : ℕ) : Finset N3 := cel n \ inner n
theorem mem_inner : u ∈ inner n ↔ ∀ i, 2 ≤ u i ∧ u i < n - 2 := by simp [inner]
theorem inner_sub (n : ℕ) : inner n ⊆ cel n := fun _ hu =>
  mem_cel.2 fun i => by have := mem_inner.1 hu i; omega
theorem mem_skin : u ∈ skin n ↔ (∀ i, u i < n) ∧ ∃ i, u i ≤ 1 ∨ n ≤ u i + 2 := by
  rw [skin, mem_sdiff, mem_cel, mem_inner]
  constructor
  · rintro ⟨h, h'⟩
    push_neg at h'
    obtain ⟨i, hi⟩ := h'
    exact ⟨h, i, by have := h i; omega⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨h, fun h' => by have := h' i; omega⟩

theorem card_skin (n : ℕ) : (skin n).card = n ^ 3 - (n - 4) ^ 3 := by
  rw [skin, card_sdiff_of_subset (inner_sub n), inner, cel, Fintype.card_piFinset, Fintype.card_piFinset]
  simp [Nat.sub_sub]
theorem card_le (hn : 4 ≤ n) : (skin n).card ≤ 12 * n ^ 2 := by
  rw [card_skin, Nat.sub_le_iff_le_add]
  have h' : (4 : ℤ) ≤ n := by exact_mod_cast hn
  suffices (n : ℤ)^3 ≤ 12 * n^2 + ((n - 4 : ℕ) : ℤ)^3 by exact_mod_cast this
  rw [Nat.cast_sub hn]
  push_cast
  linarith

/-- Faces of two adjacent shell cells, oriented in the positive direction. -/
def seams (n : ℕ) : Finset (Fin 3 × N3) := (eT n).filter fun e => eS e ∈ skin n ∧ eG e ∈ skin n
theorem mem_seams {e : Fin 3 × N3} : e ∈ seams n ↔ e.2 ∈ skin n ∧ nx e.1 e.2 ∈ skin n := by
  rw [seams, mem_filter, and_iff_right_of_imp]
  · rfl
  · rintro ⟨hs, hg⟩
    exact mem_eT.2 ⟨(mem_skin.1 hs).1, by simpa [eG, nx_s] using (mem_skin.1 hg).1 e.1⟩

/-- At a non-origin vertex one can decrease a positive coordinate while
keeping another coordinate in the shell. -/
theorem step_down (hu : u ∈ skin n) (hnz : 0 < ∑ i, u i) :
    ∃ d, 0 < u d ∧ pv d u ∈ skin n := by
  obtain ⟨h, i, hi⟩ := mem_skin.1 hu
  have key : ∃ d j, 0 < u d ∧ j ≠ d ∧ (u j ≤ 1 ∨ n ≤ u j + 2) := by
    by_cases hz : ∃ j, u j = 0
    · obtain ⟨j, hj⟩ := hz
      obtain ⟨d, hd⟩ : ∃ d, 0 < u d := by
        by_contra hh; push_neg at hh
        rw [sum_eq_zero fun k _ => Nat.le_zero.1 (hh k)] at hnz
        omega
      exact ⟨d, j, hd, fun he => by rw [he] at hj; omega, Or.inl (by omega)⟩
    · push_neg at hz
      by_cases he : i = 0
      · exact ⟨1, i, Nat.pos_of_ne_zero (hz _), by subst i; decide, hi⟩
      · exact ⟨0, i, Nat.pos_of_ne_zero (hz _), he, hi⟩
  obtain ⟨d, j, hd, hj, hb⟩ := key
  refine ⟨d, hd, mem_skin.2 ⟨fun k => ?_, j, by rw [pv_n hj]; exact hb⟩⟩
  by_cases hk : k = d
  · subst k; rw [pv_s]; have := h d; omega
  · rw [pv_n hk]; exact h k

theorem conn (hn : 0 < n) : Conn (skin n) (seams n) eS eG := by
  have path : ∀ k : ℕ, ∀ u : N3, ∑ i, u i = k → u ∈ skin n →
      Relation.ReflTransGen (Step (seams n) eS eG) u 0 := by
    intro k; induction k with
    | zero => intro u hu _; rw [show u = 0 from funext fun i => by simpa using (sum_eq_zero_iff.1 hu) i (mem_univ i)]
    | succ k ih =>
      intro u hu hm
      obtain ⟨d, hd, hp⟩ := step_down hm (by omega)
      have he : (d, pv d u) ∈ seams n := mem_seams.2 ⟨hp, by simpa only [nx_pv hd] using hm⟩
      refine (Relation.ReflTransGen.single ⟨_, he, Or.inr ⟨rfl, nx_pv hd⟩⟩).trans (ih _ ?_ hp)
      have h1 := Finset.add_sum_erase univ (pv d u) (mem_univ d)
      have h2 := Finset.add_sum_erase univ u (mem_univ d)
      have h3 : ∑ i ∈ univ.erase d, pv d u i = ∑ i ∈ univ.erase d, u i :=
        sum_congr rfl fun i hi => pv_n (ne_of_mem_erase hi) u
      rw [pv_s] at h1; omega
  refine ⟨⟨0, mem_skin.2 ⟨fun _ => hn, 0, Or.inl (by simp)⟩⟩, fun _ he => (mem_seams.1 he).1,
    fun _ he => (mem_seams.1 he).2, fun u hu v hv => (path _ u rfl hu).trans ?_⟩
  refine Relation.ReflTransGen.symmetric ?_ (path _ v rfl hv)
  rintro x y ⟨e, he, h⟩
  exact ⟨e, he, h.symm⟩
#print axioms card_le
#print axioms conn
end FH.C8

