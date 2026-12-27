/-
Interface for physical coefficient representations at fixed labels.
No choice of H19 envelope, expectation or support sum appears in Fixed.
-/
import FH.J86S_Atoms
import FH.J86S_EventMeas

open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {n : ℕ} {z : Fin n → Index Q} {M : ℝ} {F : Q.Ω → ℂ}
  {ι : Type*}

structure Bounds (Q : HR.Path L) (f : Link L → HI.Site L → ℝ)
    (d : Link L → ℝ) (ω : Q.Ω) (r : Index Q → ℝ) : Prop where
  nn : ∀ i, 0 ≤ r i
  read : ∀ i t, 0 < t → t ≤ 1 → ∀ j, |readAt Q f d i ω t j| ≤ r i

/-- Fixed site, cell and link labels. A history may select arbitrary
time samples on (0,1], including repeated legs. For zero R legs this
is simply the deterministic mass bound on the coefficient. -/
structure Fixed (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (z : Fin n → Index Q) (M : ℝ) (F : Q.Ω → ℂ) : Prop where
  meas : AEStronglyMeasurable F Q.ℙ
  bound : ∀ᵐ ω ∂Q.ℙ, ∀ r, Bounds Q f d ω r → ‖F ω‖ ≤ M * ∏ j, r (z j)

theorem Fixed.none (hm : AEStronglyMeasurable F Q.ℙ)
    (hf : ∀ᵐ ω ∂Q.ℙ, ‖F ω‖ ≤ M) :
    Fixed Q f d ![] M F := by
  refine ⟨hm, ?_⟩
  filter_upwards [hf] with ω hω
  intro r _
  simpa only [Fin.prod_univ_zero,mul_one] using hω

/-- Finite representation with a possibly random number of atoms. -/
theorem Fixed.finite (s : Q.Ω → Finset ι) (c : Q.Ω → ι → ℂ)
    (t : Q.Ω → ι → Fin n → ℝ) (k : Q.Ω → ι → Fin n → Readout)
    (hfm : AEStronglyMeasurable F Q.ℙ)
    (he : ∀ᵐ ω ∂Q.ℙ, F ω = ∑ i ∈ s ω, atom (c ω i)
      (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j)))
    (hm : ∀ᵐ ω ∂Q.ℙ, ∑ i ∈ s ω, ‖c ω i‖ ≤ M)
    (ht : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ s ω, ∀ j, 0 < t ω i j ∧ t ω i j ≤ 1) :
    Fixed Q f d z M F := by
  refine ⟨hfm, ?_⟩
  filter_upwards [he,hm,ht] with ω hw hmω htω
  intro r hr
  rw [hw]
  exact finite_atom _ _ _ (fun j => hr.nn (z j)) hmω
    fun i hi j => hr.read (z j) _ (htω i hi j).1 (htω i hi j).2 _

/-- Integral representation. No joint selection of the auxiliary
parameterizations is needed. Only F itself must be a.e. measurable
as a function of history. -/
theorem Fixed.integral [MeasurableSpace ι] (ν : Q.Ω → Measure ι)
    (c : Q.Ω → ι → ℂ) (t : Q.Ω → ι → Fin n → ℝ)
    (k : Q.Ω → ι → Fin n → Readout)
    (hfm : AEStronglyMeasurable F Q.ℙ)
    (he : ∀ᵐ ω ∂Q.ℙ, F ω = ∫ i, atom (c ω i)
      (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j)) ∂ν ω)
    (hc : ∀ᵐ ω ∂Q.ℙ, Integrable (fun i => ‖c ω i‖) (ν ω))
    (hm : ∀ᵐ ω ∂Q.ℙ, (∫ i, ‖c ω i‖ ∂ν ω) ≤ M)
    (ha : ∀ᵐ ω ∂Q.ℙ, AEStronglyMeasurable (fun i => atom (c ω i)
      (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j))) (ν ω))
    (ht : ∀ᵐ ω ∂Q.ℙ, ∀ᵐ i ∂ν ω, ∀ j, 0 < t ω i j ∧ t ω i j ≤ 1) :
    Fixed Q f d z M F := by
  refine ⟨hfm, ?_⟩
  filter_upwards [he,hc,hm,ha,ht] with ω hw hcω hmω haω htω
  intro r hr
  rw [hw]
  refine (integral_atom _ _ _ (fun j => hr.nn (z j)) hcω hmω haω ?_).2
  filter_upwards [htω] with i hi
  exact fun j => hr.read (z j) _ (hi j).1 (hi j).2 _

/-- Near-minimizing representations can be used along any sequence
of mass bounds converging to the intended mass. -/
theorem Fixed.of_tendsto {u : ℕ → ℝ} {G : ℕ → Q.Ω → ℂ}
    (h : ∀ m, Fixed Q f d z (u m) (G m))
    (hu : Tendsto u atTop (𝓝 M))
    (hg : ∀ᵐ ω ∂Q.ℙ, Tendsto (fun m => G m ω) atTop (𝓝 (F ω))) :
    Fixed Q f d z M F := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m => (h m).meas) hg, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun m => (h m).bound),hg] with ω hw hω
  intro r hr
  exact le_of_tendsto_of_tendsto' hω.norm (hu.mul_const _) (fun m => hw m r hr)

/-- Plug the H19 envelope into a fixed-label bound. -/
theorem Fixed.eval (h : Fixed Q f d z M F) {g : Index Q → Q.Ω → ℝ}
    (hg : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ‖F ω‖ ≤ M * ∏ j, g (z j) ω := by
  filter_upwards [h.bound,hg.read hl] with ω hw hr
  exact hw (fun i => g i ω) ⟨fun i => hg.nn i ω, hr⟩

theorem Fixed.eval0 (h : Fixed Q f d ![] M F) :
    ∀ᵐ ω ∂Q.ℙ, (∃ r, Bounds Q f d ω r) → ‖F ω‖ ≤ M := by
  filter_upwards [h.bound] with ω hw
  rintro ⟨r,hr⟩
  simpa using hw r hr

theorem Fixed.eval1 {i : Index Q} (h : Fixed Q f d ![i] M F)
    {g : Index Q → Q.Ω → ℝ} (hg : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ‖F ω‖ ≤ M * g i ω := by
  simpa using h.eval hg hl

theorem Fixed.eval2 {i j : Index Q} (h : Fixed Q f d ![i,j] M F)
    {g : Index Q → Q.Ω → ℝ} (hg : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ‖F ω‖ ≤ M * (g i ω * g j ω) := by
  simpa [Fin.prod_univ_two] using h.eval hg hl

end FH.J86S
#print axioms FH.J86S.Fixed.none
#print axioms FH.J86S.Fixed.finite
#print axioms FH.J86S.Fixed.integral
#print axioms FH.J86S.Fixed.of_tendsto
#print axioms FH.J86S.Fixed.eval
#print axioms FH.J86S.Fixed.eval0
#print axioms FH.J86S.Fixed.eval1
#print axioms FH.J86S.Fixed.eval2
