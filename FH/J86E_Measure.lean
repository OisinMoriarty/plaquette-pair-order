/-
Absolute convergence, measurability and expectation for the labelled VV
sum and for summable coefficients under an integrable pointwise majorant.
-/
import FH.J86E_Sampling

open FH.HI MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FH.J86.E

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The signed sum is an actual integrable function. Its expectation is
also the sum of the termwise expectations. -/
structure L1Family (P : Measure Ω) (F : α → Ω → V) (g : Ω → ℝ) : Prop where
  term : ∀ a, Integrable (F a) P
  absolute : ∀ᵐ ω ∂P, Summable fun a => ‖F a ω‖
  bound : ∀ᵐ ω ∂P, ‖∑' a, F a ω‖ ≤ g ω
  total : Integrable (fun ω => ∑' a, F a ω) P
  exchange : HasSum (fun a => ∫ ω, F a ω ∂P) (∫ ω, ∑' a, F a ω ∂P)

variable [Countable α] [CompleteSpace V]

theorem dominated_family {F : α → Ω → V} {b : α → Ω → ℝ}
    (hmeas : ∀ a, AEStronglyMeasurable (F a) P)
    (hb : ∀ a, ∀ᵐ ω ∂P, ‖F a ω‖ ≤ b a ω)
    (hbs : ∀ᵐ ω ∂P, Summable fun a => b a ω)
    (hbi : Integrable (fun ω => ∑' a, b a ω) P) :
    L1Family P F (fun ω => ∑' a, b a ω) := by
  have ha : ∀ᵐ ω ∂P, ∀ a, ‖F a ω‖ ≤ b a ω := ae_all_iff.mpr hb
  have hi : ∀ a, Integrable (F a) P := by
    intro a
    refine hbi.mono' (hmeas a) ?_
    filter_upwards [ha, hbs] with ω h hsum
    exact (h a).trans (hsum.le_tsum a fun c _ => (norm_nonneg _).trans (h c))
  have hs : ∀ᵐ ω ∂P, Summable fun a => ‖F a ω‖ := by
    filter_upwards [ha, hbs] with ω h hsum
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hsum
  have hbnd : ∀ᵐ ω ∂P, ‖∑' a, F a ω‖ ≤ ∑' a, b a ω := by
    filter_upwards [ha, hbs, hs] with ω h hsum hs'
    exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum h hsum)
  have hlim : ∀ᵐ ω ∂P, HasSum (fun a => F a ω) (∑' a, F a ω) :=
    hs.mono fun _ h => h.of_norm.hasSum
  have hm : AEStronglyMeasurable (fun ω => ∑' a, F a ω) P := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset α))
      (f := fun s ω => ∑ a ∈ s, F a ω) ?_ hlim
    intro s
    exact (integrable_finset_sum s fun a _ => hi a).aestronglyMeasurable
  exact ⟨hi, hs, hbnd, hbi.mono' hm hbnd,
    hasSum_integral_of_dominated_convergence b hmeas hb hbs hbi hlim⟩

theorem weighted_family {F : α → Ω → V} {w : α → ℝ} {g : Ω → ℝ}
    (hmeas : ∀ a, AEStronglyMeasurable (F a) P)
    (hb : ∀ a, ∀ᵐ ω ∂P, ‖F a ω‖ ≤ w a * g ω)
    (hs : Summable w) (hi : Integrable g P) :
    L1Family P F (fun ω => (∑' a, w a) * g ω) := by
  have he : (fun ω => ∑' a, w a * g ω) = (fun ω => (∑' a, w a) * g ω) :=
    funext fun _ => tsum_mul_right
  rw [← he]
  refine dominated_family (b := fun a ω => w a * g ω) hmeas hb
    (Eventually.of_forall fun ω => hs.mul_right (g ω)) ?_
  rw [he]
  exact hi.const_mul _

theorem constant_family [IsFiniteMeasure P] {F : α → Ω → V} {w : α → ℝ}
    (hmeas : ∀ a, AEStronglyMeasurable (F a) P)
    (hb : ∀ a, ∀ᵐ ω ∂P, ‖F a ω‖ ≤ w a) (hs : Summable w) :
    L1Family P F (fun _ => ∑' a, w a) :=
  dominated_family (b := fun a _ => w a) hmeas hb (Eventually.of_forall fun _ => hs)
    (integrable_const _)

variable {L J : ℕ} [NeZero L] {B : Book L J α} {A C δ : ℝ}
  {f : Link L → HI.Site L → ℝ}

theorem all_pair_L1 [IsFiniteMeasure P] (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : Columns f C) (i j : Link L) (k l : Fin J) {K : α → Ω → Density L V}
    (hk : ∀ a, ∀ᵐ ω ∂P, VV B A a k l (K a ω))
    (hmeas : ∀ a x y, AEStronglyMeasurable (fun ω => K a ω x y) P) :
    L1Family P (fun a ω => pair f i j (K a ω)) (fun _ => fullTable B f A k l i j) :=
  constant_family (fun a => pair_meas f i j (hmeas a))
    (fun a => (hk a).mono fun _ h => PairOK.bound h f (B.center a).1 i j)
    (block_summable h8 hA hC hc k l i j)

theorem H20_L1 [IsProbabilityMeasure P] (h8 : B.H8 5 δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : Columns f C) (i : Link L) (k l : Fin J) {K : α → Ω → Density L V}
    (hk : ∀ a, ∀ᵐ ω ∂P, VV B A a k l (K a ω))
    (hmeas : ∀ a x y, AEStronglyMeasurable (fun ω => K a ω x y) P) :
    Integrable (fun ω => ∑' a, pair f i i (K a ω)) P ∧
    (∀ᵐ ω ∂P, ‖∑' a, pair f i i (K a ω)‖ ≤ qAll B f A (i, k)) ∧
    (∫ ω, ‖∑' a, pair f i i (K a ω)‖ ∂P) ≤ qAll B f A (i, k) := by
  have h := all_pair_L1 h8 hA hC hc i i k l hk hmeas
  have he : ∀ᵐ ω ∂P, ‖∑' a, pair f i i (K a ω)‖ ≤ qAll B f A (i, k) :=
    h.bound.mono fun _ hω => hω.trans (Finset.single_le_sum
      (f := fun t => fullTable B f A k t i i)
      (fun t _ => full_nonneg B f hA k t i i) (Finset.mem_univ l))
  refine ⟨h.total, he, ?_⟩
  exact (integral_mono_ae h.total.norm (integrable_const _) he).trans (by simp)

end FH.J86.E

#print axioms FH.J86.E.dominated_family
#print axioms FH.J86.E.weighted_family
#print axioms FH.J86.E.constant_family
#print axioms FH.J86.E.all_pair_L1
#print axioms FH.J86.E.H20_L1
