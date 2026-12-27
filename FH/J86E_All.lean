/-
Deterministic H20 and the varying-test estimate on summable families.
The summability is deduced from H8 on finite subsets.
-/
import FH.J86E_Slice

open FH.HI Filter
open scoped Topology
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} [NeZero L] {α : Type*}

def entryTest (i j : Link L) : Table L :=
  fun x y => if x = i ∧ y = j then 1 else 0

theorem test_entry (i j : Link L) (p : Table L) : test (entryTest i j) p = p i j := by
  change (∑ x, ∑ y, p x y * (if x = i ∧ y = j then 1 else 0)) = _
  simp [ite_and, mul_ite]

theorem entry_bound (i j : Link L) : TestBound (entryTest i j) 1 := by
  refine schur_test zero_le_one ?_ ?_
  · intro x
    by_cases h : x = i <;> simp [entryTest, h, abs_ite]
  · intro y
    by_cases h : y = j <;> simp [entryTest, h, abs_ite]

def fullTable (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ)
    (k l : Fin J) : Table L := fun i j => ∑' a, block B f A a k l i j

variable {B : Book L J α} {A C D δ : ℝ} {f : Link L → HI.Site L → ℝ}

theorem block_summable (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (k l : Fin J) (i j : Link L) : Summable (fun a => block B f A a k l i j) := by
  refine summable_of_sum_le (fun a => block_nonneg B f hA a k l i j)
    (c := c20 A C * δ * Nn L) (fun s => ?_)
  have hh := finite_test h8 hA hC hc zero_le_one (fun _ => entryTest i j)
    (fun _ => entry_bound i j) s k
  simp only [test_entry, mul_one] at hh
  have he := Finset.single_le_sum (f := fun t => finiteTable B f A s k t i j)
    (fun t _ => finite_nonneg B f hA s k t i j) (Finset.mem_univ l)
  simpa only [finiteTable, Finset.sum_apply] using he.trans hh

theorem full_nonneg (B : Book L J α) (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (k l : Fin J) (i j : Link L) : 0 ≤ fullTable B f A k l i j :=
  tsum_nonneg fun a => block_nonneg B f hA a k l i j

theorem finite_le_full (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (s : Finset α) (k l : Fin J) (i j : Link L) :
    finiteTable B f A s k l i j ≤ fullTable B f A k l i j := by
  simp only [finiteTable, Finset.sum_apply]
  exact (block_summable h8 hA hC hc k l i j).sum_le_tsum s
    (fun a _ => block_nonneg B f hA a k l i j)

theorem finite_tendsto (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (k l : Fin J) (i j : Link L) :
    Tendsto (fun s : Finset α => finiteTable B f A s k l i j)
      atTop (𝓝 (fullTable B f A k l i j)) := by
  simp only [finiteTable, Finset.sum_apply]
  exact (block_summable h8 hA hC hc k l i j).hasSum

theorem full_test (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (hD : 0 ≤ D) (M : Fin J → Table L) (ht : ∀ l, TestBound (M l) D) (k : Fin J) :
    ∑ l, test (M l) (fullTable B f A k l) ≤ c20 A C * D * δ * Nn L := by
  refine le_of_tendsto (f := fun s : Finset α =>
    ∑ l, test (M l) (finiteTable B f A s k l)) (x := atTop) ?_
    (Eventually.of_forall fun s => finite_test h8 hA hC hc hD M ht s k)
  refine tendsto_finset_sum _ fun l _ => ?_
  change Tendsto (fun s => ∑ i, ∑ j, finiteTable B f A s k l i j * M l i j)
    atTop (𝓝 (∑ i, ∑ j, fullTable B f A k l i j * M l i j))
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (finite_tendsto h8 hA hC hc k l i j).mul_const _

def qAll (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ)
    (p : Link L × Fin J) : ℝ := ∑ l, fullTable B f A p.2 l p.1 p.1

theorem qAll_nonneg (B : Book L J α) (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (p : Link L × Fin J) : 0 ≤ qAll B f A p :=
  Finset.sum_nonneg fun _ _ => full_nonneg B f hA _ _ _ _

theorem qAll_sum (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (k : Fin J) : ∑ i, qAll B f A (i, k) ≤ c20 A C * δ * Nn L := by
  have hh := full_test h8 hA hC hc zero_le_one (fun _ => diagonal fun _ => 1)
    (fun _ => trace_test) k
  simp only [test_diagonal, mul_one] at hh
  unfold qAll
  rw [Finset.sum_comm]
  exact hh

section density
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pair_summable [CompleteSpace V] (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (i j : Link L) (k l : Fin J) {K : α → Density L V}
    (hk : ∀ a, VV B A a k l (K a)) : Summable (fun a => pair f i j (K a)) :=
  (block_summable h8 hA hC hc k l i j).of_norm_bounded
    (fun a => PairOK.bound (hk a) f (B.center a).1 i j)

theorem all_pair (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (i j : Link L) (k l : Fin J) {K : α → Density L V}
    (hk : ∀ a, VV B A a k l (K a)) :
    ‖∑' a, pair f i j (K a)‖ ≤ fullTable B f A k l i j := by
  have hs : Summable (fun a => ‖pair f i j (K a)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => PairOK.bound (hk a) f (B.center a).1 i j) (block_summable h8 hA hC hc k l i j)
  exact (norm_tsum_le_tsum_norm hs).trans <| hs.tsum_le_tsum
    (fun a => PairOK.bound (hk a) f (B.center a).1 i j) (block_summable h8 hA hC hc k l i j)

theorem all_diag (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (i : Link L) (k l : Fin J) {K : α → Density L V} (hk : ∀ a, VV B A a k l (K a)) :
    ‖∑' a, pair f i i (K a)‖ ≤ qAll B f A (i, k) :=
  (all_pair h8 hA hC hc i i k l hk).trans <|
    Finset.single_le_sum (f := fun t => fullTable B f A k t i i)
      (fun t _ => full_nonneg B f hA k t i i) (Finset.mem_univ l)

theorem H20_all (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    {T : Type*} [Nonempty T]
    (l : Link L → Fin J → T → Fin J) (K : Link L → Fin J → T → α → Density L V)
    (hk : ∀ i k t a, VV B A a k (l i k t) (K i k t a)) :
    (∀ i k, (⨆ t, ‖∑' a, pair f i i (K i k t a)‖) ≤ qAll B f A (i, k)) ∧
    (∀ k, ∑ i, qAll B f A (i, k) ≤ c20 A C * δ * Nn L) :=
  ⟨fun i k => ciSup_le fun t => all_diag h8 hA hC hc i k (l i k t) (hk i k t),
    qAll_sum h8 hA hC hc⟩

theorem all_sum_sup (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    {T : Type*} [Nonempty T]
    (l : Link L → Fin J → T → Fin J) (K : Link L → Fin J → T → α → Density L V)
    (hk : ∀ i k t a, VV B A a k (l i k t) (K i k t a)) (k : Fin J) :
    ∑ i, (⨆ t, ‖∑' a, pair f i i (K i k t a)‖) ≤ c20 A C * δ * Nn L := by
  obtain ⟨h, hq⟩ := H20_all h8 hA hC hc l K hk
  exact (Finset.sum_le_sum fun i _ => h i k).trans (hq k)

end density
end FH.J86.E

#print axioms FH.J86.E.test_entry
#print axioms FH.J86.E.entry_bound
#print axioms FH.J86.E.block_summable
#print axioms FH.J86.E.full_nonneg
#print axioms FH.J86.E.finite_le_full
#print axioms FH.J86.E.finite_tendsto
#print axioms FH.J86.E.full_test
#print axioms FH.J86.E.qAll_nonneg
#print axioms FH.J86.E.qAll_sum
#print axioms FH.J86.E.pair_summable
#print axioms FH.J86.E.all_pair
#print axioms FH.J86.E.all_diag
#print axioms FH.J86.E.H20_all
#print axioms FH.J86.E.all_sum_sup
