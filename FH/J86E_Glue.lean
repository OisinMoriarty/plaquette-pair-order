/-
The common summation step for finite and summable correction families.
Every input to the core bounds is at a fixed link or link pair and cell
or cell pair. The next module supplies them label by label.
-/
import FH.J86E_Local

open FH.HI MeasureTheory Filter
noncomputable section
namespace FH.J86.E

variable {Ω V γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup V] {F : Ω → V} {b c : ℝ}

/-- Uniform pathwise bound with a measurable integrand. -/
structure Bounded (P : Measure Ω) (F : Ω → V) (b : ℝ) : Prop where
  meas : AEStronglyMeasurable F P
  bound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ b

theorem Bounded.mono (h : Bounded P F b) (he : b ≤ c) : Bounded P F c :=
  ⟨h.meas, h.bound.mono fun _ hω => hω.trans he⟩

theorem Bounded.estimate [IsProbabilityMeasure P] (h : Bounded P F b) : Estimate P F b :=
  Estimate.const h.meas h.bound

theorem Bounded.sum (s : Finset γ) {G : γ → Ω → V} {w : γ → ℝ}
    (h : ∀ a ∈ s, Bounded P (G a) (w a)) :
    Bounded P (fun ω => ∑ a ∈ s, G a ω) (∑ a ∈ s, w a) := by
  constructor
  · have he : (fun ω => ∑ a ∈ s, G a ω) = (∑ a ∈ s, G a) :=
      funext fun ω => (Finset.sum_apply _ _ _).symm
    rw [he]
    exact Finset.aestronglyMeasurable_sum s fun a ha => (h a ha).meas
  · have he : ∀ᵐ ω ∂P, ∀ a ∈ s, ‖G a ω‖ ≤ w a :=
      (ae_ball_iff s.finite_toSet.countable).mpr fun a ha => (h a ha).bound
    exact he.mono fun ω hω => (norm_sum_le _ _).trans (Finset.sum_le_sum hω)

variable [NormedSpace ℝ V]

theorem Bounded.family [Countable γ] [CompleteSpace V] [IsFiniteMeasure P]
    {G : γ → Ω → V} {w : γ → ℝ} (h : ∀ a, Bounded P (G a) (w a)) (hs : Summable w) :
    L1Family P G (fun _ => ∑' a, w a) :=
  constant_family (fun a => (h a).meas) (fun a => (h a).bound) hs

theorem Bounded.tsum [Countable γ] [CompleteSpace V] [IsFiniteMeasure P]
    {G : γ → Ω → V} {w : γ → ℝ} (h : ∀ a, Bounded P (G a) (w a)) (hs : Summable w) :
    Bounded P (fun ω => ∑' a, G a ω) (∑' a, w a) :=
  ⟨(Bounded.family h hs).total.aestronglyMeasurable, (Bounded.family h hs).bound⟩

abbrev Single (L J : ℕ) (Ω V : Type*) := Fin J → Link L → Ω → V
abbrev Double (L J : ℕ) (Ω V : Type*) := Fin J → Fin J → Link L → Link L → Ω → V

variable {L J : ℕ} [NeZero L] {U : Shifts J} {q M : Grid L J} {W D : ℝ}

def diagValue (X : Single L J Ω V) : Ω → V := fun ω => ∑ k, ∑ i, X k i ω

def offValue (Y : Double L J Ω V) : Ω → V := fun ω => ∑ k, ∑ l, ∑ i, ∑ j, Y k l i j ω

omit [NormedSpace ℝ V] in
theorem correction_sum [IsProbabilityMeasure P] (hq : Slice q W) (hD : 0 ≤ D)
    (ht : ∀ k l, TestBound (M k l) D) {Y : Double L J Ω V}
    (hy : ∀ k l i j, Bounded P (Y k l i j) (window U q k l i j * M k l i j)) :
    Estimate P (offValue Y) ((U.card : ℝ)^2 * W * D * J) := by
  have line : ∀ k l, Estimate P (fun ω => ∑ i, ∑ j, Y k l i j ω)
      (test (M k l) (window U q k l)) := fun k l =>
    Estimate.sum Finset.univ fun i _ => Estimate.sum Finset.univ fun j _ =>
      (hy k l i j).estimate
  have rows : ∀ k, Estimate P (fun ω => ∑ l, ∑ i, ∑ j, Y k l i j ω)
      ((U.card : ℝ)^2 * W * D) := fun k =>
    (Estimate.sum Finset.univ fun l _ => line k l).mono <|
      (hq.window U).tests hD (M k) (ht k) k
  refine (Estimate.sum Finset.univ (fun k _ => rows k)).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]

variable {α : Type*} {Q : HR.Path L} {B : Book L Q.J α} {C A δ K : ℝ}
  {f : Link L → HI.Site L → ℝ}

def item5Value (X : Single L J Ω V) (Y : Double L J Ω V) : Ω → V :=
  fun ω => diagValue X ω + offValue Y ω

def thirdValue (X Z : Single L J Ω V) : Ω → V :=
  fun ω => ∑ k, ∑ i, (X k i ω + Z k i ω)

def budget5 (n W D K δ : ℝ) (J : ℕ) : ℝ := n * W * (4 * K) * J + n^2 * W * (64 * D * δ) * J

def budget3 (n W D K δ : ℝ) (J : ℕ) : ℝ := n * W * (K + 2 * D * δ) * J

theorem item5_core (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    {U : Shifts Q.J} {M : Grid L Q.J} (ht : ∀ k l, TestBound (M k l) (64 * D * δ))
    {X : Single L Q.J Q.Ω V} {Y : Double L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hy : ∀ k l i j, Bounded Q.ℙ (Y k l i j) (window U (fullTable B f A) k l i j * M k l i j)) :
    Estimate Q.ℙ (item5Value X Y)
      (budget5 U.card (c20 A C * δ * Nn L) D K δ Q.J) := by
  letI := h.prob
  have ha := h.bare d.slice (U := U) hm (fun k i => (hx k i).mono fun _ hω => hω.diag d)
  have hb := correction_sum d.slice (mul_nonneg (mul_nonneg (by norm_num) hD) d.small) ht hy
  exact ha.add hb

theorem third_core (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    {U : Shifts Q.J} {X Z : Single L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hz : ∀ k i, Bounded Q.ℙ (Z k i) (halo U (fullTable B f A) (i,k) * (2 * D * δ))) :
    Estimate Q.ℙ (thirdValue X Z)
      (budget3 U.card (c20 A C * δ * Nn L) D K δ Q.J) := by
  refine h.third d.slice (U := U) (mul_nonneg (mul_nonneg (by norm_num) hD) d.small)
    (F := fun k i ω => X k i ω + Z k i ω) (fun k i => (hm k i).add (hz k i).meas) ?_
  intro k i
  filter_upwards [hx k i, (hz k i).bound] with ω hω hw
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hω.diag d) hw)

end FH.J86.E

#print axioms FH.J86.E.Bounded.mono
#print axioms FH.J86.E.Bounded.estimate
#print axioms FH.J86.E.Bounded.sum
#print axioms FH.J86.E.Bounded.family
#print axioms FH.J86.E.Bounded.tsum
#print axioms FH.J86.E.correction_sum
#print axioms FH.J86.E.item5_core
#print axioms FH.J86.E.third_core
