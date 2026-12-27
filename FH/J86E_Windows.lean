/-
Sampling on one cell or a fixed number of adjacent cells. Each shift is
a permutation of the actual finite time torus, including the seam. This
retains a single time factor even for independent mollifiers.
-/
import FH.J86E_All

open FH.HI
noncomputable section
namespace FH.J86.E

abbrev Shifts (J : ℕ) := Finset (Equiv.Perm (Fin J))

def same (J : ℕ) : Shifts J := {Equiv.refl _}

def nearby (J : ℕ) [NeZero J] : Shifts J := by
  classical
  exact {Equiv.refl _, Equiv.addRight (1 : Fin J), Equiv.addRight (-1 : Fin J)}

def Included {J : ℕ} (U : Shifts J) (k t : Fin J) := ∃ σ ∈ U, σ k = t

variable {J L : ℕ}

theorem same_card (J : ℕ) : ((same J).card : ℝ) = 1 := by simp [same]

theorem same_iff (k t : Fin J) : Included (same J) k t ↔ t = k := by
  simp [Included, same, eq_comm]

theorem nearby_card (J : ℕ) [NeZero J] : ((nearby J).card : ℝ) ≤ 3 := by
  classical
  have hh : (nearby J).card ≤ 3 := by
    unfold nearby
    exact (Finset.card_insert_le _ _).trans <|
      Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  exact_mod_cast hh

theorem nearby_iff [NeZero J] (k t : Fin J) :
    Included (nearby J) k t ↔ t = k ∨ t = k + 1 ∨ t = k - 1 := by
  classical
  simp [Included, nearby, sub_eq_add_neg, eq_comm]

abbrev Grid (L J : ℕ) := Fin J → Fin J → Table L

/-- W controls one slice, hence no J in W. -/
structure Slice [NeZero L] (q : Grid L J) (W : ℝ) : Prop where
  nonneg : ∀ k l i j, 0 ≤ q k l i j
  tests : ∀ {D : ℝ}, 0 ≤ D → ∀ M : Fin J → Table L, (∀ l, TestBound (M l) D) →
    ∀ k, ∑ l, test (M l) (q k l) ≤ W * D

/-- Two independent sampling windows, for the AA correction. -/
def window (U : Shifts J) (q : Grid L J) : Grid L J :=
  fun k l => ∑ σ ∈ U, ∑ τ ∈ U, q (σ k) (τ l)

/-- For diagonal tests count only the first window, with the second
density time already covered by the sum over the whole support. -/
def halo (U : Shifts J) (q : Grid L J) (p : Link L × Fin J) : ℝ :=
  ∑ σ ∈ U, ∑ t, q (σ p.2) t p.1 p.1

variable [NeZero L] {q : Grid L J} {W : ℝ} {U : Shifts J}

theorem Slice.window_nonneg (h : Slice q W) (U : Shifts J) (k l : Fin J) (i j : Link L) :
    0 ≤ window U q k l i j := by
  simp only [window, Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nonneg _ _ _ _

theorem Slice.halo_nonneg (h : Slice q W) (U : Shifts J) (p : Link L × Fin J) :
    0 ≤ halo U q p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h.nonneg _ _ _ _

theorem Slice.le_window (h : Slice q W) {k l s t : Fin J} (hs : Included U k s)
    (ht : Included U l t) (i j : Link L) : q s t i j ≤ window U q k l i j := by
  obtain ⟨σ, hσ, rfl⟩ := hs
  obtain ⟨τ, hτ, rfl⟩ := ht
  simp only [window, Finset.sum_apply]
  exact (Finset.single_le_sum (f := fun ν => q (σ k) (ν l) i j)
    (fun _ _ => h.nonneg _ _ _ _) hτ).trans <|
      Finset.single_le_sum (f := fun μ => ∑ ν ∈ U, q (μ k) (ν l) i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => h.nonneg _ _ _ _) hσ

theorem Slice.le_halo (h : Slice q W) {k s : Fin J} (hs : Included U k s)
    (t : Fin J) (i : Link L) : q s t i i ≤ halo U q (i, k) := by
  obtain ⟨σ, hσ, rfl⟩ := hs
  exact (Finset.single_le_sum (f := fun l => q (σ k) l i i)
    (fun _ _ => h.nonneg _ _ _ _) (Finset.mem_univ t)).trans <|
      Finset.single_le_sum (f := fun μ => ∑ l, q (μ k) l i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => h.nonneg _ _ _ _) hσ

theorem Slice.shift_test (h : Slice q W) {D : ℝ} (hD : 0 ≤ D) (M : Fin J → Table L)
    (ht : ∀ l, TestBound (M l) D) (k : Fin J) (τ : Equiv.Perm (Fin J)) :
    ∑ l, test (M l) (q k (τ l)) ≤ W * D := by
  have e := Equiv.sum_comp τ (fun t => test (M (τ.symm t)) (q k t))
  simp only [Equiv.symm_apply_apply] at e
  rw [e]
  exact h.tests hD (fun t => M (τ.symm t)) (fun t => ht _) k

theorem Slice.window (h : Slice q W) (U : Shifts J) :
    Slice (E.window U q) ((U.card : ℝ)^2 * W) := by
  refine ⟨h.window_nonneg U, ?_⟩
  intro D hD M ht k
  simp only [E.window, map_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _σ ∈ U, ∑ _τ ∈ U, W * D := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun τ _ => h.shift_test hD M ht (σ k) τ
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem Slice.halo_test (h : Slice q W) (U : Shifts J) {D : ℝ} (hd : 0 ≤ D)
    (d : Link L → ℝ) (ht : TestBound (diagonal d) D) (k : Fin J) :
    ∑ i, halo U q (i, k) * d i ≤ (U.card : ℝ) * W * D := by
  simp only [halo, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _σ ∈ U, W * D := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Finset.sum_comm]
      simpa only [test_diagonal] using h.tests hd (fun _ => diagonal d) (fun _ => ht) (σ k)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem Slice.halo_sum (h : Slice q W) (U : Shifts J) (k : Fin J) :
    ∑ i, halo U q (i, k) ≤ (U.card : ℝ) * W := by
  simpa using h.halo_test U zero_le_one (fun _ => 1) trace_test k

variable {α : Type*} {B : Book L J α} {A C δ : ℝ} {f : Link L → HI.Site L → ℝ}

theorem finite_slice (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (s : Finset α) : Slice (finiteTable B f A s) (c20 A C * δ * Nn L) := by
  refine ⟨finite_nonneg B f hA s, ?_⟩
  intro D hD M ht k
  exact (finite_test h8 hA hC hc hD M ht s k).trans (le_of_eq (by ring))

theorem full_slice (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C) :
    Slice (fullTable B f A) (c20 A C * δ * Nn L) := by
  refine ⟨full_nonneg B f hA, ?_⟩
  intro D hD M ht k
  exact (full_test h8 hA hC hc hD M ht k).trans (le_of_eq (by ring))

end FH.J86.E

#print axioms FH.J86.E.same_card
#print axioms FH.J86.E.same_iff
#print axioms FH.J86.E.nearby_card
#print axioms FH.J86.E.nearby_iff
#print axioms FH.J86.E.Slice.window_nonneg
#print axioms FH.J86.E.Slice.halo_nonneg
#print axioms FH.J86.E.Slice.le_window
#print axioms FH.J86.E.Slice.le_halo
#print axioms FH.J86.E.Slice.shift_test
#print axioms FH.J86.E.Slice.window
#print axioms FH.J86.E.Slice.halo_test
#print axioms FH.J86.E.Slice.halo_sum
#print axioms FH.J86.E.finite_slice
#print axioms FH.J86.E.full_slice
