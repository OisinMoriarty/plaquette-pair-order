/-
FH.A_Fock: fermion operators as matrices, for A.1-A.4 and Theorem 0.1 of the working text.md. 
`P` = finite set of plaquettes, `I` = internal modes of a plaquette (site × spin, or layer × site × spin).
The Fock space has basis `Finset (P × I)`, the vector of `S = {m₁ < m₂ < …}` being `c†_{m₁}c†_{m₂}…|vac⟩`.
The order is `rk : P × I → ℕ`, injective; the modes of a plaquette are consecutive (used only from A.4 on).
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.A
open Matrix

variable {M : Type} [Fintype M] [DecidableEq M]

/-- operators on the Fock space over the modes `M` -/
abbrev Op (M : Type) := Matrix (Finset M) (Finset M) ℂ

/-- number of occupied modes before `m` -/
def before (rk : M → ℕ) (m : M) (S : Finset M) : ℕ := (S.filter (fun k => rk k < rk m)).card

/-- annihilation: `c_m |S⟩ = (-1)^{#before m} |S∖m⟩` if `m ∈ S`, and `0` otherwise. Row = output. -/
def ann (rk : M → ℕ) (m : M) : Op M := fun T S =>
  if m ∈ S ∧ T = S.erase m then (-1) ^ before rk m S else 0

/-- creation = adjoint -/
def cre (rk : M → ℕ) (m : M) : Op M := (ann rk m)ᴴ

theorem cre_apply (rk : M → ℕ) (m : M) (T S : Finset M) :
    cre rk m T S = if m ∉ S ∧ T = insert m S then (-1) ^ before rk m S else 0 := by
  simp only [cre, conjTranspose_apply, ann]
  by_cases h : m ∉ S ∧ T = insert m S
  · have h1 : m ∈ T ∧ S = T.erase m := by
      obtain ⟨h1, rfl⟩ := h; exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert h1).symm⟩
    rw [if_pos h, if_pos h1]
    have : before rk m T = before rk m S := by
      obtain ⟨_, rfl⟩ := h
      unfold before; rw [Finset.filter_insert, if_neg (lt_irrefl _)]
    simp [this]
  · rw [if_neg h, if_neg, star_zero]
    rintro ⟨h1, rfl⟩
    exact h ⟨Finset.notMem_erase _ _, (Finset.insert_erase h1).symm⟩

theorem before_erase {rk : M → ℕ} {m k : M} {S : Finset M} (hk : k ∈ S) :
    before rk m S = before rk m (S.erase k) + if rk k < rk m then 1 else 0 := by
  unfold before
  rw [Finset.filter_erase]
  split_ifs with h
  · exact (Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hk, h⟩)).symm
  · rw [Finset.erase_eq_of_notMem]; · rfl
    simp [h]

theorem before_insert {rk : M → ℕ} {m k : M} {S : Finset M} (hk : k ∉ S) :
    before rk m (insert k S) = before rk m S + if rk k < rk m then 1 else 0 := by
  have := before_erase (rk := rk) (m := m) (Finset.mem_insert_self k S)
  rwa [Finset.erase_insert hk] at this

/-- product of two operators that map basis vectors to multiples of basis vectors -/
theorem ann_mul_apply (rk : M → ℕ) (m : M) (B : Op M) (T S : Finset M) :
    (ann rk m * B) T S = if m ∉ T then (-1) ^ before rk m T * B (insert m T) S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h' : m ∈ T
  swap
  · have h := h'
    rw [if_pos h, Finset.sum_eq_single (insert m T)]
    · unfold ann; rw [if_pos ⟨Finset.mem_insert_self _ _, (Finset.erase_insert h).symm⟩, before_insert h]; simp
    · intro U _ hU; unfold ann; rw [if_neg, zero_mul]
      rintro ⟨h1, rfl⟩; exact hU (Finset.insert_erase h1).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg (by simpa using h')]
    apply Finset.sum_eq_zero; intro U _; unfold ann; rw [if_neg, zero_mul]
    rintro ⟨_, rfl⟩; exact absurd h' (Finset.notMem_erase _ _)

theorem cre_mul_apply (rk : M → ℕ) (m : M) (B : Op M) (T S : Finset M) :
    (cre rk m * B) T S = if m ∈ T then (-1) ^ before rk m (T.erase m) * B (T.erase m) S else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (T.erase m)]
    · rw [cre_apply, if_pos ⟨Finset.notMem_erase _ _, (Finset.insert_erase h).symm⟩]
    · intro U _ hU; rw [cre_apply, if_neg, zero_mul]
      rintro ⟨h1, rfl⟩; exact hU (Finset.erase_insert h1).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero; intro U _; rw [cre_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩; exact h (Finset.mem_insert_self _ _)

/-- `{c_m, c_m†} = 1` -/
theorem car_same (rk : M → ℕ) (m : M) : ann rk m * cre rk m + cre rk m * ann rk m = 1 := by
  ext T S
  rw [Matrix.add_apply, ann_mul_apply, cre_mul_apply, Matrix.one_apply]
  by_cases h : m ∈ T
  · rw [if_neg (by simpa using h), if_pos h, zero_add]
    unfold ann
    by_cases e : T = S
    · subst e; rw [if_pos ⟨h, rfl⟩, if_pos rfl, before_erase h]; simp [← mul_pow]
    · rw [if_neg, if_neg e, mul_zero]
      rintro ⟨h1, h2⟩; exact e (by rw [← Finset.insert_erase h, h2, Finset.insert_erase h1])
  · rw [if_pos h, if_neg h, add_zero, cre_apply]
    by_cases e : T = S
    · subst e; rw [if_pos ⟨h, rfl⟩, if_pos rfl]; simp [← mul_pow]
    · rw [if_neg, if_neg e, mul_zero]
      rintro ⟨h1, h2⟩; exact e (by rw [← Finset.erase_insert h, h2, Finset.erase_insert h1])

theorem sgn {a b : ℕ} {rk : M → ℕ} (hrk : Function.Injective rk) {m k : M} (hmk : m ≠ k) :
    ((-1 : ℂ) ^ (a + if rk k < rk m then 1 else 0) * (-1) ^ b) = - ((-1) ^ (b + if rk m < rk k then 1 else 0) * (-1) ^ a) := by
  have : rk m ≠ rk k := fun h => hmk (hrk h)
  rcases lt_or_gt_of_ne this with h | h
  · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring

/-- `{c_m, c_k} = 0` for `m ≠ k` -/
theorem car_ann (rk : M → ℕ) (hrk : Function.Injective rk) {m k : M} (hmk : m ≠ k) :
    ann rk m * ann rk k + ann rk k * ann rk m = 0 := by
  ext T S
  rw [Matrix.add_apply, ann_mul_apply, ann_mul_apply, Matrix.zero_apply]
  by_cases h1 : m ∈ T
  · rw [if_neg (by simpa using h1), zero_add]
    have : ann rk m (insert k T) S = 0 := by
      unfold ann; rw [if_neg]
      rintro ⟨h3, h4⟩; apply Finset.notMem_erase m S; rw [← h4]; exact Finset.mem_insert_of_mem h1
    rw [this]; simp
  by_cases h2 : k ∈ T
  · rw [if_pos h1, if_neg (by simpa using h2)]
    unfold ann; rw [if_neg]; · simp
    rintro ⟨h3, h4⟩; apply Finset.notMem_erase k S; rw [← h4]; exact Finset.mem_insert_of_mem h2
  rw [if_pos h1, if_pos h2]
  have a1 : k ∉ insert m T := by simp [hmk.symm, h2]
  have a2 : m ∉ insert k T := by simp [hmk, h1]
  unfold ann
  by_cases e : S = insert k (insert m T)
  · have e' : S = insert m (insert k T) := by rw [e, Finset.insert_comm]
    rw [if_pos ⟨by rw [e]; exact Finset.mem_insert_self _ _, by rw [e, Finset.erase_insert a1]⟩,
      if_pos ⟨by rw [e']; exact Finset.mem_insert_self _ _, by rw [e', Finset.erase_insert a2]⟩]
    nth_rewrite 1 [e]; rw [before_insert a1, before_insert h1]
    rw [e', before_insert a2, before_insert h2]
    rw [if_neg (lt_irrefl (rk k)), if_neg (lt_irrefl (rk m)), add_zero, add_zero]
    have := sgn (a := before rk k T) (b := before rk m T) hrk hmk.symm
    rw [mul_comm] at this; rw [this]; ring
  · rw [if_neg, if_neg]; · simp
    · rintro ⟨h3, h4⟩; exact e (by rw [Finset.insert_comm, h4, Finset.insert_erase h3])
    · rintro ⟨h3, h4⟩; exact e (by rw [h4, Finset.insert_erase h3])

/-- `{c_m, c_k†} = 0` for `m ≠ k` -/
theorem car_mixed (rk : M → ℕ) (hrk : Function.Injective rk) {m k : M} (hmk : m ≠ k) :
    ann rk m * cre rk k + cre rk k * ann rk m = 0 := by
  ext T S
  rw [Matrix.add_apply, ann_mul_apply, cre_mul_apply, Matrix.zero_apply]
  by_cases h1 : m ∈ T
  · rw [if_neg (by simpa using h1), zero_add]
    split_ifs with h2
    · unfold ann; rw [if_neg, mul_zero]
      rintro ⟨h3, h4⟩; apply Finset.notMem_erase m S; rw [← h4]; exact Finset.mem_erase.2 ⟨hmk, h1⟩
    · rfl
  rw [if_pos h1, cre_apply]
  by_cases h2 : k ∈ T
  · rw [if_pos h2]; unfold ann
    by_cases e : S = insert m (T.erase k)
    · have a1 : m ∉ T.erase k := fun h => h1 (Finset.mem_of_mem_erase h)
      have a2 : k ∉ S := by rw [e]; simp [hmk.symm]
      have a3 : insert m T = insert k S := by
        rw [e, Finset.insert_comm, Finset.insert_erase h2]
      rw [if_pos ⟨a2, a3⟩, if_pos ⟨by rw [e]; exact Finset.mem_insert_self _ _, by rw [e, Finset.erase_insert a1]⟩]
      have b1 := before_erase (rk := rk) (m := m) h2
      have b2 : before rk k S = before rk k (T.erase k) + if rk m < rk k then 1 else 0 := by
        rw [e, before_insert a1]
      have b3 : before rk m S = before rk m (T.erase k) := by
        rw [e, before_insert a1, if_neg (lt_irrefl _), add_zero]
      rw [b1, b2, b3]
      have := sgn (a := before rk m (T.erase k)) (b := before rk k (T.erase k)) hrk hmk
      rcases lt_or_gt_of_ne (fun h => hmk (hrk h) : rk m ≠ rk k) with h | h
      · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
      · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
    · rw [if_neg, if_neg]; · simp
      · rintro ⟨h3, h4⟩; exact e (by rw [h4, Finset.insert_erase h3])
      · rintro ⟨h3, h4⟩; apply e
        have : S = (insert m T).erase k := by rw [h4, Finset.erase_insert h3]
        rw [this, Finset.erase_insert_of_ne hmk]
  · rw [if_neg h2, if_neg]; · simp
    rintro ⟨h3, h4⟩
    have : k ∈ insert m T := by rw [h4]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact hmk h.symm
    · exact h2 h

#print axioms car_same
#print axioms car_ann
#print axioms car_mixed
end FH.A
