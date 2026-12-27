/-
H20 on finite labelled families, and a stronger estimate for varying
row/column tests at every pair of cells. No counting of time samples.
-/
import FH.J86D_Book
import FH.J86E_Pairs

open FH.HI
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} [NeZero L] {α : Type*}

def sites (B : Book L J α) (a : α) (k : Fin J) : Finset (HI.Site L) :=
  Finset.univ.filter fun x => (x, k) ∈ B.X a

theorem sites_mem {B : Book L J α} {a : α} {k : Fin J} {x : HI.Site L} :
    x ∈ sites B a k ↔ (x, k) ∈ B.X a := by simp [sites]

theorem sites_count (B : Book L J α) (a : α) (k : Fin J) (u : ℝ) :
    ((sites B a k).card : ℝ) * u = ∑ x, if (x, k) ∈ B.X a then u else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem sites_sum (B : Book L J α) (a : α) :
    ∑ l : Fin J, ((sites B a l).card : ℝ) = ((B.X a).card : ℝ) := by
  calc
    _ = ∑ l : Fin J, ∑ x, if (x, l) ∈ B.X a then (1:ℝ) else 0 := by
      exact Finset.sum_congr rfl fun l _ => by simpa using sites_count B a l 1
    _ = ∑ z : Cell L J, if z ∈ B.X a then (1:ℝ) else 0 :=
      (Fintype.sum_prod_type_right (fun z => if z ∈ B.X a then (1:ℝ) else 0)).symm
    _ = _ := by rw [← Finset.sum_filter]; simp

variable {B : Book L J α} {n : ℕ} {A C D δ : ℝ} {f : Link L → HI.Site L → ℝ}

theorem sites_radius (B : Book L J α) (a : α) (k : Fin J) :
    ∀ x ∈ sites B a k, (dinf (x - (B.center a).1) : ℝ) ≤ B.w a :=
  fun x hx => B.dist_le a (x, k) (sites_mem.mp hx) _ (B.mem a)

/-- Charge each possible *first* site directly to H8. No injectivity
condition on labels, no sum over time layers on the right. -/
theorem sites_h8 (h : B.H8 n δ) (s : Finset α) (k : Fin J) :
    ∑ a ∈ s, ((sites B a k).card : ℝ) * (B.w a ^ n * B.mass a) ≤ δ * Nn L := by
  simp only [sites_count]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x : HI.Site L, δ := Finset.sum_le_sum fun x _ => h (x, k) s
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cardSite, mul_comm]

/-- A bounds fixed normalizations, including any inverse-factorial loss
in passing from the jet norm to a derivative. -/
def block (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ)
    (a : α) (k l : Fin J) : Table L :=
  env f (B.center a).1 (sites B a k) (sites B a l) (A * B.mass a)

def finiteTable (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ)
    (s : Finset α) (k l : Fin J) : Table L :=
  ∑ a ∈ s, block B f A a k l

def c20 (A C : ℝ) := 8 * A * C^2

theorem c20_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ c20 A C := by unfold c20; positivity

theorem block_nonneg (B : Book L J α) (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (a : α) (k l : Fin J) (i j : Link L) : 0 ≤ block B f A a k l i j :=
  env_nonneg _ _ _ _ (mul_nonneg hA (B.nonneg a)) i j

theorem finite_nonneg (B : Book L J α) (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (s : Finset α) (k l : Fin J) (i j : Link L) : 0 ≤ finiteTable B f A s k l i j := by
  simp only [finiteTable, Finset.sum_apply]
  exact Finset.sum_nonneg fun a _ => block_nonneg B f hA a k l i j

/-- Fix a, k. Sum the second density site and time *together* as cells
of the same support, using at most 8w³ labels, even across the seam. -/
theorem block_test (B : Book L J α) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (hD : 0 ≤ D) (M : Fin J → Table L) (ht : ∀ l, TestBound (M l) D)
    (a : α) (k : Fin J) :
    ∑ l, test (M l) (block B f A a k l) ≤
      (c20 A C * D) * (((sites B a k).card : ℝ) * (B.w a^5 * B.mass a)) := by
  have hma := B.nonneg a
  calc
    _ ≤ ∑ l : Fin J, ((sites B a k).card : ℝ) *
        ((sites B a l).card * ((A * B.mass a) * (D * (C * B.w a)^2))) :=
      Finset.sum_le_sum fun l _ =>
        test_env hc hC (mul_nonneg hA hma) (sites_radius B a k) (sites_radius B a l) (ht l)
    _ = ((sites B a k).card : ℝ) *
        ((B.X a).card * ((A * B.mass a) * (D * (C * B.w a)^2))) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, sites_sum]
    _ ≤ ((sites B a k).card : ℝ) *
        ((8 * B.w a^3) * ((A * B.mass a) * (D * (C * B.w a)^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (B.card a) (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by unfold c20; ring

theorem finite_test (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (hD : 0 ≤ D) (M : Fin J → Table L) (ht : ∀ l, TestBound (M l) D)
    (s : Finset α) (k : Fin J) :
    ∑ l, test (M l) (finiteTable B f A s k l) ≤ c20 A C * D * δ * Nn L := by
  simp only [finiteTable, map_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun a _ => block_test B hA hC hc hD M ht a k).trans ?_
  rw [← Finset.mul_sum, mul_assoc (c20 A C * D)]
  exact mul_le_mul_of_nonneg_left (sites_h8 h8 s k) (mul_nonneg (c20_nonneg hA C) hD)

/-- A deterministic per-link envelope valid for *any* second cell. -/
def qFin (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ) (s : Finset α)
    (p : Link L × Fin J) : ℝ :=
  ∑ l, finiteTable B f A s p.2 l p.1 p.1

theorem qFin_nonneg (B : Book L J α) (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (s : Finset α) (p : Link L × Fin J) : 0 ≤ qFin B f A s p :=
  Finset.sum_nonneg fun _ _ => finite_nonneg B f hA s _ _ _ _

theorem qFin_sum (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (s : Finset α) (k : Fin J) :
    ∑ i, qFin B f A s (i, k) ≤ c20 A C * δ * Nn L := by
  have hh := finite_test h8 hA hC hc zero_le_one (fun _ => diagonal fun _ => 1)
    (fun _ => trace_test) s k
  simp only [test_diagonal, mul_one] at hh
  unfold qFin
  rw [Finset.sum_comm]
  exact hh

section density
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Density (L : ℕ) (V : Type*) := HI.Site L → HI.Site L → V

/-- Fixed label of the full VV kernel, after testing in time. -/
def VV (B : Book L J α) (A : ℝ) (a : α) (k l : Fin J) (K : Density L V) : Prop :=
  PairOK (sites B a k) (sites B a l) (A * B.mass a) K

omit [NormedSpace ℝ V] in
theorem VV.of_legs {a : α} {k l : Fin J} {K : Density L V}
    (left : ∀ y, ZeroLeg fun x => K x y) (right : ∀ x, ZeroLeg (K x))
    (locality : ∀ x y, K x y ≠ 0 → (x, k) ∈ B.X a ∧ (y, l) ∈ B.X a)
    (mass : ∀ x y, ‖K x y‖ ≤ A * B.mass a) : VV B A a k l K := by
  refine ⟨left, right, fun x y => ?_⟩
  split
  · exact mass x y
  · rename_i h
    have hz : K x y = 0 := by
      by_contra hne
      exact h ⟨sites_mem.mpr (locality x y hne).1, sites_mem.mpr (locality x y hne).2⟩
    rw [hz, norm_zero]

theorem finite_pair (f : Link L → HI.Site L → ℝ) (s : Finset α) (i j : Link L) (k l : Fin J)
    {K : α → Density L V} (hk : ∀ a ∈ s, VV B A a k l (K a)) :
    ‖∑ a ∈ s, pair f i j (K a)‖ ≤ finiteTable B f A s k l i j := by
  simp only [finiteTable, Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
    PairOK.bound (hk a ha) f (B.center a).1 i j)

theorem finite_diag (f : Link L → HI.Site L → ℝ) (hA : 0 ≤ A)
    (s : Finset α) (i : Link L) (k l : Fin J)
    {K : α → Density L V} (hk : ∀ a ∈ s, VV B A a k l (K a)) :
    ‖∑ a ∈ s, pair f i i (K a)‖ ≤ qFin B f A s (i, k) :=
  (finite_pair f s i i k l hk).trans <|
    Finset.single_le_sum (f := fun t => finiteTable B f A s k t i i)
      (fun t _ => finite_nonneg B f hA s k t i i) (Finset.mem_univ l)

/-- H20 for arbitrary finite labels. A sample may contain a history, two
density times, and all auxiliary data. The same deterministic q works for
every sample, and q is summed *after* taking the per-link supremum. -/
theorem H20_finite (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (s : Finset α) {T : Type*} [Nonempty T]
    (l : Link L → Fin J → T → Fin J) (K : Link L → Fin J → T → α → Density L V)
    (hk : ∀ i k t a, a ∈ s → VV B A a k (l i k t) (K i k t a)) :
    (∀ i k, (⨆ t, ‖∑ a ∈ s, pair f i i (K i k t a)‖) ≤ qFin B f A s (i, k)) ∧
    (∀ k, ∑ i, qFin B f A s (i, k) ≤ c20 A C * δ * Nn L) :=
  ⟨fun i k => ciSup_le fun t => finite_diag f hA s i k (l i k t) (hk i k t),
    qFin_sum h8 hA hC hc s⟩

/-- Sum of link-wise suprema, a stronger order than a single supremum of the sum. -/
theorem finite_sum_sup (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : Columns f C)
    (s : Finset α) {T : Type*} [Nonempty T]
    (l : Link L → Fin J → T → Fin J) (K : Link L → Fin J → T → α → Density L V)
    (hk : ∀ i k t a, a ∈ s → VV B A a k (l i k t) (K i k t a)) (k : Fin J) :
    ∑ i, (⨆ t, ‖∑ a ∈ s, pair f i i (K i k t a)‖) ≤ c20 A C * δ * Nn L := by
  obtain ⟨h, hq⟩ := H20_finite h8 hA hC hc s l K hk
  exact (Finset.sum_le_sum fun i _ => h i k).trans (hq k)

end density
end FH.J86.E

#print axioms FH.J86.E.sites_mem
#print axioms FH.J86.E.sites_count
#print axioms FH.J86.E.sites_sum
#print axioms FH.J86.E.sites_radius
#print axioms FH.J86.E.sites_h8
#print axioms FH.J86.E.c20_nonneg
#print axioms FH.J86.E.block_nonneg
#print axioms FH.J86.E.finite_nonneg
#print axioms FH.J86.E.block_test
#print axioms FH.J86.E.finite_test
#print axioms FH.J86.E.qFin_nonneg
#print axioms FH.J86.E.qFin_sum
#print axioms FH.J86.E.VV.of_legs
#print axioms FH.J86.E.finite_pair
#print axioms FH.J86.E.finite_diag
#print axioms FH.J86.E.H20_finite
#print axioms FH.J86.E.finite_sum_sup
