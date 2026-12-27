/-
A tuple with one silent member is silent. On matched tuples the product
of the scales cancels exactly.
-/
import FH.Axis_Law
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

variable {n : ℕ} {A : Fin n → Label M g} {B : Fin n → Label (zero M) g}

theorem Silent.block (h : ∀ i, Law (A i)) (X : Finset M.Cell)
    (i : Fin n) (hi : Silent (A i)) : Silent (Axis.block X A) := by
  haveI : ∀ i, IsFiniteMeasure (A i).π₀ := fun i => (h i).1
  have he := (Measure.quasiMeasurePreserving_eval (fun j => (A j).π₀) i).ae hi
  unfold Silent
  dsimp only [Axis.block]
  filter_upwards [he] with θ ht
  intro ω G s y
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (ht ω G _ y),mul_zero]

theorem finite_prod {α : Fin n → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (S : ∀ i, Set (α i)) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Measure.pi (fun i => ENNReal.ofReal (r i) • (μ i).restrict (S i)) =
      ENNReal.ofReal (∏ i, r i) • (Measure.pi μ).restrict (Set.pi Set.univ S) := by
  haveI : ∀ i, IsFiniteMeasure (ENNReal.ofReal (r i) • (μ i).restrict (S i)) :=
    fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,ENNReal.ofReal_prod_of_nonneg (fun i _ => (hr i).le)]

theorem Match.block {X Y : Finset M.Cell} (he : X = Y)
    (l : ∀ i, Law (A i)) (h : ∀ i, Match (A i) (B i)) :
    Match (Axis.block X A) (Axis.block (M:=zero M) Y B) := by
  subst Y
  choose S r a hs hr hm hk using h
  have hb := funext hk
  subst B
  haveI : ∀ i, IsFiniteMeasure (A i).π₀ := fun i => (l i).1
  let δ := ((n.factorial : ℝ)⁻¹) * ∏ i, a i
  refine ⟨Set.pi Set.univ S,∏ i, r i,δ,MeasurableSet.univ_pi hs,
    Finset.prod_pos (fun i _ => hr i),?_,?_⟩
  · intro θ ho ω G s
    obtain ⟨i,hi⟩ : ∃ i, θ i ∉ S i := by
      by_contra! hn
      exact ho (fun i _ => hn i)
    dsimp only [Axis.block]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hm i _ hi ω G _),mul_zero]
  · have hp := finite_prod (fun i => (A i).π₀) S r hr
    dsimp only [Axis.block,crop,δ]
    rw [hp]
    congr 1
    funext ω G θ s y
    dsimp only
    rw [Finset.prod_div_distrib,Complex.ofReal_prod,mul_div_assoc]
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Match.block
#print axioms FH.RiskH.Axis.Silent.block
