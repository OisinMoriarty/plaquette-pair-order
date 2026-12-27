/-
One contracted coefficient with the history and the spatial and cell
labels fixed.  The deterministic mass includes the total variation of
the coefficient after the bounded density factors have been paid.
This file handles finite atomic representations, general measures,
approximation to the infimum in the kernel norm and limits.
-/
import FH.J86S_Left

open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {ι : Type*} {n : ℕ} {M : ℝ}

/-- Two samples with the same leg can have different times. Products
are indexed by the leg number, not by a set of sampled values. -/
def atom (c : ℂ) (y : Fin n → ℝ) : ℂ :=
  c * ∏ j, (y j : ℂ)

theorem atom_le {c : ℂ} {y r : Fin n → ℝ} (hy : ∀ j, |y j| ≤ r j) :
    ‖atom c y‖ ≤ ‖c‖ * ∏ j, r j := by
  unfold atom
  simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hy j)) (norm_nonneg _)

theorem finite_atom (s : Finset ι) (c : ι → ℂ) (y : ι → Fin n → ℝ)
    {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hm : ∑ i ∈ s, ‖c i‖ ≤ M)
    (hy : ∀ i ∈ s, ∀ j, |y i j| ≤ r j) :
    ‖∑ i ∈ s, atom (c i) (y i)‖ ≤ M * ∏ j, r j := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => atom_le (hy i hi)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hm (Finset.prod_nonneg fun j _ => hr j)

/-- Integration over auxiliary parameters. The density c can carry a
complex phase. The underlying measure ν need not be a probability law. -/
theorem integral_atom [MeasurableSpace ι] (ν : Measure ι)
    (c : ι → ℂ) (y : ι → Fin n → ℝ)
    {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hc : Integrable (fun i => ‖c i‖) ν) (hm : (∫ i, ‖c i‖ ∂ν) ≤ M)
    (ha : AEStronglyMeasurable (fun i => atom (c i) (y i)) ν)
    (hy : ∀ᵐ i ∂ν, ∀ j, |y i j| ≤ r j) :
    Integrable (fun i => atom (c i) (y i)) ν ∧
    ‖∫ i, atom (c i) (y i) ∂ν‖ ≤ M * ∏ j, r j := by
  have hb : ∀ᵐ i ∂ν, ‖atom (c i) (y i)‖ ≤ ‖c i‖ * ∏ j, r j :=
    hy.mono fun _ hi => atom_le hi
  have hi := (hc.mul_const (∏ j, r j)).mono' ha hb
  refine ⟨hi,(norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi.norm (hc.mul_const _) hb).trans ?_)⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hm (Finset.prod_nonneg fun j _ => hr j)

/-- Apply after selecting a near minimizer separately at each history.
No measurable choice of minimizing representations is needed. -/
theorem of_approx {U : ℝ} {v : ℂ} (h : ∀ ε > (0:ℝ), ‖v‖ ≤ (M+ε) * U) :
    ‖v‖ ≤ M * U := by
  have hlim : Tendsto (fun ε : ℝ => (M+ε) * U) (𝓝[>] (0:ℝ)) (𝓝 (M * U)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := M) |>.add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) |>.mul_const U)
  exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin fun ε he => h ε he)

theorem of_limit {F : ι → ℂ} {v : ℂ} {l : Filter ι} [l.NeBot]
    (hf : Tendsto F l (𝓝 v)) (h : ∀ᶠ i in l, ‖F i‖ ≤ M) : ‖v‖ ≤ M :=
  le_of_tendsto hf.norm h

/-- Genuine sample values on a fixed history, retaining the midpoint
and the left version without interchanging a supremum and expectation. -/
inductive Readout
| right
| left
| mid

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {g : Index Q → Q.Ω → ℝ}

def readAt (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (z : Index Q) (ω : Q.Ω) (t : ℝ) : Readout → ℝ
  | .right => Rt Q f d z.1 z.2 t ω
  | .left => Rleft Q f d z t ω
  | .mid => Rmid Q f d z.1 z.2 t ω

theorem Control.read (h : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ∀ (z : Index Q) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ j, |readAt Q f d z ω t j| ≤ g z ω := by
  filter_upwards [h.dom,h.left hl,h.mid hl] with ω hr hv hm
  intro z t ht ht' j
  cases j with
  | right => exact hr z t ht.le ht'
  | left => exact hv z t ht ht'
  | mid => exact hm z t ht ht'

theorem Control.finite_atom (h : Control Q f d g) (hl : LeftVersion Q)
    (z : Fin n → Index Q) (s : Q.Ω → Finset ι) (c : Q.Ω → ι → ℂ)
    (t : Q.Ω → ι → Fin n → ℝ) (k : Q.Ω → ι → Fin n → Readout)
    (hm : ∀ᵐ ω ∂Q.ℙ, ∑ i ∈ s ω, ‖c ω i‖ ≤ M)
    (ht : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ s ω, ∀ j, 0 < t ω i j ∧ t ω i j ≤ 1) :
    ∀ᵐ ω ∂Q.ℙ, ‖∑ i ∈ s ω, atom (c ω i)
      (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j))‖ ≤ M * ∏ j, g (z j) ω := by
  filter_upwards [h.read hl,hm,ht] with ω hw hmω htω
  refine J86S.finite_atom _ _ _ (fun j => h.nn (z j) ω) hmω ?_
  exact fun i hi j => hw (z j) _ (htω i hi j).1 (htω i hi j).2 _

/-- Fixed-history kernel integral. The measure may vary with history.
Measurability of the contracted output as a function of history is a
separate input to Charge, for instance from a measurable kernel. -/
theorem Control.integral_atom [MeasurableSpace ι] (h : Control Q f d g)
    (hl : LeftVersion Q) (z : Fin n → Index Q) (ν : Q.Ω → Measure ι)
    (c : Q.Ω → ι → ℂ) (t : Q.Ω → ι → Fin n → ℝ)
    (k : Q.Ω → ι → Fin n → Readout)
    (hc : ∀ᵐ ω ∂Q.ℙ, Integrable (fun i => ‖c ω i‖) (ν ω))
    (hm : ∀ᵐ ω ∂Q.ℙ, (∫ i, ‖c ω i‖ ∂ν ω) ≤ M)
    (ha : ∀ᵐ ω ∂Q.ℙ, AEStronglyMeasurable (fun i => atom (c ω i)
      (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j))) (ν ω))
    (ht : ∀ᵐ ω ∂Q.ℙ, ∀ᵐ i ∂ν ω, ∀ j, 0 < t ω i j ∧ t ω i j ≤ 1) :
    ∀ᵐ ω ∂Q.ℙ, Integrable (fun i => atom (c ω i)
       (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j))) (ν ω) ∧
      ‖∫ i, atom (c ω i)
       (fun j => readAt Q f d (z j) ω (t ω i j) (k ω i j)) ∂ν ω‖ ≤ M * ∏ j, g (z j) ω := by
  filter_upwards [h.read hl,hc,hm,ha,ht] with ω hw hcω hmω haω htω
  refine J86S.integral_atom _ _ _ (fun j => h.nn (z j) ω) hcω hmω haω ?_
  filter_upwards [htω] with i hi
  exact fun j => hw (z j) _ (hi j).1 (hi j).2 _

theorem atom_zero (c : ℂ) (v : Fin 0 → ℝ) : atom c v = c := by simp [atom]

theorem atom_one (c : ℂ) (v : Fin 1 → ℝ) : atom c v = c * v 0 := by simp [atom]

theorem atom_two (c : ℂ) (v : Fin 2 → ℝ) : atom c v = c * (v 0 * v 1 : ℂ) := by
  simp [atom,Fin.prod_univ_two]

end FH.J86S
#print axioms FH.J86S.atom_le
#print axioms FH.J86S.finite_atom
#print axioms FH.J86S.integral_atom
#print axioms FH.J86S.of_approx
#print axioms FH.J86S.of_limit
#print axioms FH.J86S.Control.read
#print axioms FH.J86S.Control.finite_atom
#print axioms FH.J86S.Control.integral_atom
#print axioms FH.J86S.atom_zero
#print axioms FH.J86S.atom_one
#print axioms FH.J86S.atom_two
