/-
H.12–13. Fixed density labels and the three tests used below.
The two zero sums are properties of the full sampled matrix. Its entries
need not come from a representation in which each atom has zero sums.
-/
import FH.J86E_Columns

open FH.HI
noncomputable section
namespace FH.J86.E

variable {L : ℕ} [NeZero L]

abbrev Table (L : ℕ) := Link L → Link L → ℝ

/-- Outer product on all positively oriented links. -/
def outer (g h : Link L → ℝ) : Table L := fun i j => g i * h j

/-- Nonnegative entries are used for domination, and signed entries are
allowed in the Schur estimate. -/
def test (M : Table L) : Table L →ₗ[ℝ] ℝ where
  toFun q := ∑ i, ∑ j, q i j * M i j
  map_add' q r := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

def diagonal (d : Link L → ℝ) : Table L := fun i j => if i = j then d i else 0

theorem test_diagonal (d : Link L → ℝ) (q : Table L) :
    test (diagonal d) q = ∑ i, q i i * d i := by
  change (∑ i, ∑ j, q i j * (if i = j then d i else 0)) = _
  simp [mul_ite]

theorem test_nonneg {M q : Table L} (hM : ∀ i j, 0 ≤ M i j) (hq : ∀ i j, 0 ≤ q i j) :
    0 ≤ test M q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hq i j) (hM i j)

theorem test_mono {M p q : Table L} (hM : ∀ i j, 0 ≤ M i j) (hp : ∀ i j, p i j ≤ q i j) :
    test M p ≤ test M q :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hp i j) (hM i j)

/-- Only rank-one matrices are tested before summing the fixed labels. -/
def TestBound (M : Table L) (D : ℝ) : Prop :=
  ∀ (g h : Link L → ℝ) (G : ℝ), (∑ i, (g i)^2) ≤ G → (∑ i, (h i)^2) ≤ G →
    test M (outer g h) ≤ D * G

theorem schur_test {M : Table L} {D : ℝ} (hD : 0 ≤ D)
    (r : ∀ i, ∑ j, |M i j| ≤ D) (c : ∀ j, ∑ i, |M i j| ≤ D) :
    TestBound M D := by
  intro g h G hg hh
  have hq : test M (outer g h) = ∑ i, ∑ j, g i * M i j * h j := by
    change (∑ i, ∑ j, (g i * h j) * M i j) = _
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hq]
  refine (le_abs_self _).trans ((HY.schur M g h r c).trans ?_)
  calc
    _ ≤ D / 2 * (G + G) := mul_le_mul_of_nonneg_left (add_le_add hg hh) (by positivity)
    _ = D * G := by ring

/-- Bare item 5 uses the mean of the count at each link, never the
expectation of a maximum over links. -/
theorem bare_test (count : Link L → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ i, 0 ≤ count i ∧ count i ≤ K) :
    TestBound (diagonal fun i => 4 * count i) (4 * K) := by
  intro g h G hg hh
  rw [test_diagonal]
  exact (le_abs_self _).trans (HY.item5_bare g h count hK hk hg hh)

theorem trace_test : TestBound (diagonal (L := L) fun _ => 1) 1 := by
  simpa using bare_test (L := L) (fun _ => 1/4) (K := 1/4) (by norm_num)
    (by intros; constructor <;> norm_num)

section pair
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One matrix of second-density coefficients after fixing the sample.
The norm ceiling is uniform over all histories and allowed samples. -/
structure PairOK (X Y : Finset (HI.Site L)) (m : ℝ) (K : HI.Site L → HI.Site L → V) : Prop where
  left : ∀ y, ∑ x, K x y = 0
  right : ∀ x, ∑ y, K x y = 0
  entry : ∀ x y, ‖K x y‖ ≤ if x ∈ X ∧ y ∈ Y then m else 0

def pair (f : Link L → HI.Site L → ℝ) (i j : Link L) (K : HI.Site L → HI.Site L → V) : V :=
  ∑ x, ∑ y, f i x • f j y • K x y

theorem PairOK.anchor {X Y : Finset (HI.Site L)} {m : ℝ} {K : HI.Site L → HI.Site L → V}
    (hk : PairOK X Y m K) (f : Link L → HI.Site L → ℝ) (i j : Link L) (c : HI.Site L) :
    pair f i j K = ∑ x, ∑ y, (f i x - f i c) • (f j y - f j c) • K x y := by
  calc
    _ = ∑ x, ∑ y, f i x • (f j y - f j c) • K x y := by
      unfold pair
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hk.right, smul_zero, sub_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
        (f := fun x y => (f i x - f i c) • (f j y - f j c) • K x y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [sub_smul (f i _) (f i c), Finset.sum_sub_distrib, ← Finset.smul_sum,
        hk.left, smul_zero, sub_zero]

def col (f : Link L → HI.Site L → ℝ) (c x : HI.Site L) (i : Link L) : ℝ :=
  |f i x - f i c|

/-- The deterministic envelope may take the ceiling separately at every
site and link. No site-dependent time is inserted into a zero sum. -/
def env (f : Link L → HI.Site L → ℝ) (c : HI.Site L) (X Y : Finset (HI.Site L)) (m : ℝ) :
    Table L :=
  ∑ x ∈ X, ∑ y ∈ Y, m • outer (col f c x) (col f c y)

omit [NeZero L] in
theorem env_apply (f : Link L → HI.Site L → ℝ) (c : HI.Site L)
    (X Y : Finset (HI.Site L)) (m : ℝ) (i j : Link L) :
    env f c X Y m i j =
      ∑ x ∈ X, ∑ y ∈ Y, m * (|f i x - f i c| * |f j y - f j c|) := by
  simp only [env, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer, col]

omit [NeZero L] in
theorem env_nonneg (f : Link L → HI.Site L → ℝ) (c : HI.Site L)
    (X Y : Finset (HI.Site L)) {m : ℝ} (hm : 0 ≤ m) (i j : Link L) :
    0 ≤ env f c X Y m i j := by
  rw [env_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem PairOK.bound {X Y : Finset (HI.Site L)} {m : ℝ} {K : HI.Site L → HI.Site L → V}
    (hk : PairOK X Y m K) (f : Link L → HI.Site L → ℝ) (c : HI.Site L) (i j : Link L) :
    ‖pair f i j K‖ ≤ env f c X Y m i j := by
  rw [hk.anchor f i j c, env_apply]
  have restrict : ∀ a : Finset (HI.Site L), ∀ b : HI.Site L → ℝ,
      (∑ x ∈ a, b x) = ∑ x, if x ∈ a then b x else 0 := fun a b => by
    rw [← Finset.sum_filter]
    simp
  rw [restrict X]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have aux : ∀ b : HI.Site L → ℝ,
      (if x ∈ X then ∑ y, b y else 0) = ∑ y, if x ∈ X then b y else 0 := by
    intro b
    by_cases h : x ∈ X <;> simp [h]
  rw [restrict Y, aux]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk.entry x y) (abs_nonneg _)) (abs_nonneg _)).trans ?_
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ Y <;> simp [hx, hy]
  exact le_of_eq (by ring)

end pair

theorem test_env {f : Link L → HI.Site L → ℝ} {C D w m : ℝ} {c : HI.Site L}
    {X Y : Finset (HI.Site L)} {M : Table L}
    (hcol : Columns f C) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hX : ∀ x ∈ X, (dinf (x - c) : ℝ) ≤ w) (hY : ∀ y ∈ Y, (dinf (y - c) : ℝ) ≤ w)
    (hM : TestBound M D) :
    test M (env f c X Y m) ≤ X.card * (Y.card * (m * (D * (C * w)^2))) := by
  have step : ∀ x : HI.Site L, (dinf (x - c) : ℝ) ≤ w →
      (∑ i, (col f c x i)^2) ≤ (C * w)^2 := by
    intro x hx
    simp only [col, sq_abs]
    exact (hcol x c).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hx hC) 2)
  unfold env
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ _ ∈ X, ∑ _ ∈ Y, m * (D * (C * w)^2) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hM _ _ _ (step x (hX x hx)) (step y (hY y hy))) hm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

end FH.J86.E

#print axioms FH.J86.E.test_diagonal
#print axioms FH.J86.E.test_nonneg
#print axioms FH.J86.E.test_mono
#print axioms FH.J86.E.schur_test
#print axioms FH.J86.E.bare_test
#print axioms FH.J86.E.trace_test
#print axioms FH.J86.E.PairOK.anchor
#print axioms FH.J86.E.env_apply
#print axioms FH.J86.E.env_nonneg
#print axioms FH.J86.E.PairOK.bound
#print axioms FH.J86.E.test_env
