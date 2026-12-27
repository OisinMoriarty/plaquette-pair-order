/-
H.13, pathwise representations only. No expectation, smallness assumption
or use of a final item bound appears in the representation rules.
-/
import FH.J86M_Moment

open MeasureTheory Filter Topology
noncomputable section
namespace FH.J86M

/-- One factor on a fixed history. A point is an evaluation of R or
of the constant one. A sampled factor evaluates a BV profile against
increments of a signed primitive. Sums, integrals and limits include
averages over random times, left limits, and infima of representation costs. -/
inductive Leg (G : ℝ → ℝ → ℝ) : ℂ → ℝ → Prop where
  | point (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      Leg G (G s t : ℂ) 1
  | sample (hG : Increments G) (p : Grid) (v : ℕ → ℂ) :
      Leg G (p.pair v G) (cost p.n v)
  | scale (a : ℂ) {x : ℂ} {m : ℝ} (h : Leg G x m) :
      Leg G (a * x) (‖a‖ * m)
  | cap {x : ℂ} {m M : ℝ} (h : Leg G x m) (hm : m ≤ M) : Leg G x M
  | sum {ι : Type} (s : Finset ι) (x : ι → ℂ) (a : ι → ℝ)
      (h : ∀ i ∈ s, Leg G (x i) (a i)) :
      Leg G (∑ i ∈ s, x i) (∑ i ∈ s, a i)
  | integral {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (x : Θ → ℂ) (a : Θ → ℝ)
      (hx : Integrable x ν) (ha : Integrable a ν) (E : Θ → Prop)
      (he : ∀ᵐ i ∂ν, E i) (h : ∀ i, E i → Leg G (x i) (a i)) :
      Leg G (∫ i, x i ∂ν) (∫ i, a i ∂ν)
  | limit (x : ℕ → ℂ) (a : ℕ → ℝ) {y : ℂ} {m : ℝ}
      (h : ∀ n, Leg G (x n) (a n))
      (hx : Tendsto x atTop (𝓝 y)) (ha : Tendsto a atTop (𝓝 m)) : Leg G y m

namespace Leg
variable {G : ℝ → ℝ → ℝ} {x : ℂ} {m b : ℝ}

/-- A factorization cost is nonnegative, including for limits. -/
theorem nonneg (h : Leg G x m) : 0 ≤ m := by
  induction h with
  | point => exact zero_le_one
  | sample => exact cost_nonneg _ _
  | scale a _ ih => exact mul_nonneg (norm_nonneg _) ih
  | cap _ hem ih => exact ih.trans hem
  | sum _ _ _ _ ih => exact Finset.sum_nonneg ih
  | integral _ _ _ _ _ _ he _ ih =>
    exact integral_nonneg_of_ae (he.mono fun i hi => ih i hi)
  | limit _ _ _ _ ha ih => exact ge_of_tendsto ha (Eventually.of_forall ih)

theorem bound (h : Leg G x m) (hb : Bounds G b) : ‖x‖ ≤ m * b := by
  induction h with
  | point s t hs hst ht => simpa using hb s t hs hst ht
  | sample hG p v => exact p.norm_pair v hG hb
  | scale a _ ih =>
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  | cap _ hem ih => exact ih.trans (mul_le_mul_of_nonneg_right hem hb.nonneg)
  | sum _ _ _ _ ih =>
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum ih)
  | integral _ _ _ _ ha _ he _ ih =>
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (ha.mul_const b) (he.mono fun i hi => ih i hi)
  | limit _ _ _ hx ha ih =>
    exact le_of_tendsto_of_tendsto hx.norm (ha.mul tendsto_const_nhds) (Eventually.of_forall ih)

/-- A BV leg on differently tagged intervals. -/
theorem bv (hG : Increments G) (p q : Grid) (he : p.n = q.n)
    {φ : ℝ → ℂ} {M V : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t‖ ≤ M) (hV : VariationLe φ V) :
    Leg G (p.pair (φ ∘ q.t) G) (M + V) :=
  (Leg.sample hG p (φ ∘ q.t)).cap (by rw [he]; exact cost_le q hM hV)

theorem constant (z : ℂ) {M : ℝ} (hz : ‖z‖ ≤ M) :
    Leg (fun _ _ => 1) z M := by
  have h := Leg.scale z (Leg.point (G := fun _ _ => 1) 0 0 le_rfl le_rfl zero_le_one)
  simpa using h.cap (by simpa using hz : ‖z‖ * 1 ≤ M)

/-- The non-increment leg in items 3/4. -/
theorem value (R : ℝ → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Leg (fun s _ => R s) (R t : ℂ) 1 :=
  Leg.point t t ht.1 le_rfl ht.2

/-- Averaging over an auxiliary parameter. -/
theorem average {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    {x : Θ → ℂ} {a : Θ → ℝ}
    (hx : Integrable x ν) (ha : Integrable a ν) (h : ∀ᵐ i ∂ν, Leg G (x i) (a i)) :
    Leg G (∫ i, x i ∂ν) (∫ i, a i ∂ν) :=
  Leg.integral ν x a hx ha _ h fun _ hi => hi

end Leg

/-- A contracted kernel at fixed labels and one history. The scalar
cost of an atom is the modulus of its coefficient times its two leg
costs. For item 9 or 10, one leg is a bounded scalar times the constant
one. In particular use the H.11 bound on the attached column there. -/
inductive PairRep (G H : ℝ → ℝ → ℝ) : ℂ → ℝ → Prop where
  | atom (a : ℂ) {x y : ℂ} {m n : ℝ} (hx : Leg G x m) (hy : Leg H y n) :
      PairRep G H (a * x * y) (‖a‖ * m * n)
  | cap {x : ℂ} {m M : ℝ} (h : PairRep G H x m) (hm : m ≤ M) : PairRep G H x M
  | sum {ι : Type} (s : Finset ι) (x : ι → ℂ) (a : ι → ℝ)
      (h : ∀ i ∈ s, PairRep G H (x i) (a i)) :
      PairRep G H (∑ i ∈ s, x i) (∑ i ∈ s, a i)
  | integral {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) (x : Θ → ℂ) (a : Θ → ℝ)
      (hx : Integrable x ν) (ha : Integrable a ν) (E : Θ → Prop)
      (he : ∀ᵐ i ∂ν, E i) (h : ∀ i, E i → PairRep G H (x i) (a i)) :
      PairRep G H (∫ i, x i ∂ν) (∫ i, a i ∂ν)
  | limit (x : ℕ → ℂ) (a : ℕ → ℝ) {y : ℂ} {m : ℝ}
      (h : ∀ n, PairRep G H (x n) (a n))
      (hx : Tendsto x atTop (𝓝 y)) (ha : Tendsto a atTop (𝓝 m)) : PairRep G H y m

namespace PairRep
variable {G H : ℝ → ℝ → ℝ} {z : ℂ} {m : ℝ}

theorem controls (h : PairRep G H z m) : Controls G H z m := by
  induction h with
  | @atom a x y s t hx hy =>
    intro b c hb hc
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖a‖ * (s * b) * (t * c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx.bound hb) (norm_nonneg _)) (hy.bound hc)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hx.nonneg hb.nonneg))
      _ = _ := by ring
  | cap _ hm ih => exact ih.mono hm
  | sum s x a _ ih => exact Controls.sum s x a ih le_rfl
  | integral _ _ _ hx ha _ he _ ih =>
    exact (Controls.integrate hx.1 ha (he.mono fun i hi => ih i hi) le_rfl).2
  | limit _ _ _ hx ha ih => exact Controls.limit (Eventually.of_forall ih) hx ha

theorem average {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    {x : Θ → ℂ} {a : Θ → ℝ}
    (hx : Integrable x ν) (ha : Integrable a ν)
    (h : ∀ᵐ i ∂ν, PairRep G H (x i) (a i)) :
    PairRep G H (∫ i, x i ∂ν) (∫ i, a i ∂ν) :=
  PairRep.integral ν x a hx ha _ h fun _ hi => hi

theorem empty {m : ℝ} (hm : 0 ≤ m) : PairRep G H 0 m := by
  have h : PairRep G H 0 0 := by
    simpa using PairRep.sum (G := G) (H := H) (∅ : Finset Unit) (fun _ => 0)
      (fun _ => 0) (fun _ h => False.elim (Finset.notMem_empty _ h))
  exact h.cap hm

/-- Fixed sampled v-v atom in item 2. -/
theorem vv (a : ℂ) (hG : Increments G) (hH : Increments H)
    (p q : Grid) (v w : ℕ → ℂ) :
    PairRep G H (a * p.pair v G * q.pair w H) (‖a‖ * cost p.n v * cost q.n w) :=
  PairRep.atom a (Leg.sample hG p v) (Leg.sample hH q w)

/-- Fixed sampled a-v atom in item 3 or its mirror 4. -/
theorem av (a : ℂ) (R : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hH : Increments H) (q : Grid) (w : ℕ → ℂ) :
    PairRep (fun s _ => R s) H (a * (R t : ℂ) * q.pair w H) (‖a‖ * cost q.n w) := by
  simpa only [mul_one] using PairRep.atom a (Leg.value R t ht) (Leg.sample hH q w)

/-- Fixed sampled a-v-v atom in item 9 or 10. The attached density value
is charged by its supremum M and the attached column by F. -/
theorem avv (a : ℂ) {f : ℝ} {u : ℂ} {F M : ℝ} (hf : |f| ≤ F) (hu : ‖u‖ ≤ M)
    (hH : Increments H) (q : Grid) (w : ℕ → ℂ) :
    PairRep (fun _ _ => 1) H (a * ((f : ℂ) * u) * q.pair w H)
      (F * (‖a‖ * M * cost q.n w)) := by
  have h : ‖(f : ℂ) * u‖ ≤ F * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hf hu (norm_nonneg _) ((abs_nonneg _).trans hf)
  refine (PairRep.atom a (Leg.constant _ h) (Leg.sample hH q w)).cap ?_
  exact le_of_eq (by ring)

end PairRep

/-- An actual measurable contribution with a representation at almost
every history. The scalar charge m is deterministic. -/
structure Piece {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G H : ℝ → ℝ → Ω → ℝ) (Z : Ω → ℂ) (m : ℝ) : Prop where
  meas : AEStronglyMeasurable Z P
  rep : ∀ᵐ ω ∂P, PairRep (fun s t => G s t ω) (fun s t => H s t ω) (Z ω) m

theorem Piece.budget {L : ℕ} {Q : FH.HR.Path L}
    {G H : ℝ → ℝ → Q.Ω → ℝ} {Z : Q.Ω → ℂ} {b c m : ℝ}
    (h : Piece Q.ℙ G H Z m) (hm : 0 ≤ m) (hG : Q.SupL2 G b) (hH : Q.SupL2 H c) :
    L1Budget Q.ℙ Z (m * (b * c)) :=
  cauchy_fixed hG hH hm h.meas (h.rep.mono fun _ hω => hω.controls)

end FH.J86M
#print axioms FH.J86M.Leg.nonneg
#print axioms FH.J86M.Leg.bound
#print axioms FH.J86M.Leg.bv
#print axioms FH.J86M.Leg.constant
#print axioms FH.J86M.Leg.value
#print axioms FH.J86M.Leg.average
#print axioms FH.J86M.PairRep.controls
#print axioms FH.J86M.PairRep.average
#print axioms FH.J86M.PairRep.empty
#print axioms FH.J86M.PairRep.vv
#print axioms FH.J86M.PairRep.av
#print axioms FH.J86M.PairRep.avv
#print axioms FH.J86M.Piece.budget
