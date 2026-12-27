/-
  Quantitative trace control on an affine cell. The same estimate
  applies to the discrepancy from any constant exposed slope.
-/
import FH.SH_VIndex
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def wt (n : ℕ) : ℝ := ((8:ℝ)^n)⁻¹
theorem wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity
theorem wt_real {n : ℕ} (k : Cx n) : volume.real (cell n k) = wt n := by
  rw [Measure.real,cell_oc,vol_oc]
  unfold FHE.er wt
  rw [ENNReal.toReal_ofReal (by positivity)]
theorem wt_fin {n : ℕ} (k : Cx n) : volume (cell n k) ≠ ⊤ := by
  rw [cell_oc,vol_oc]
  exact ENNReal.ofReal_ne_top
theorem wt_ones (n : ℕ) : ∑ _k : Cx n, wt n = 1 := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) Q := integrableOn_const volQ_lt.ne
  have h := int_Q hi n
  simp only [setIntegral_const,wt_real,volQ1,smul_eq_mul,mul_one] at h
  exact h.symm

def err (U : V → V) {n : ℕ} (k : Cx n) (v : V) : ℝ :=
  ∫ x in cell n k, FHE.sq (U x - v)
theorem err_nn (U : V → V) {n : ℕ} (k : Cx n) (v : V) : 0 ≤ err U k v :=
  integral_nonneg fun _ => sq_nn _
theorem err_zero (U : V → V) {n : ℕ} (k : Cx n) : err U k 0 = en (cell n k) U := by
  simp [err,en]

theorem ends {n : ℕ} (k : Cx n) (φ : Table) (v : V) (i : Fin 3) :
    wt n * max |φ i (ix (key k)) - v i| |φ i (up (ix (key k)) i) - v i| ^ 2 ≤
      4 * err (RT n φ) k v := by
  let a := φ i (ix (key k))
  let b := φ i (up (ix (key k)) i)
  let A := a - (b-a)* (k i:ℕ) - v i
  let B := (2:ℝ)^n * (b-a)
  have p : (0:ℝ) < 2^n := by positivity
  have e1 : A+B*(((k i:ℕ):ℝ)/2^n) = a-v i := by unfold A B; field_simp; ring
  have e2 : A+B*((((k i:ℕ):ℝ)+1)/2^n) = b-v i := by unfold A B; field_simp; ring
  have e3 : ((2:ℝ)^n)⁻¹ ^ 3 = wt n := by
    unfold wt
    rw [inv_pow,← pow_mul,mul_comm,pow_mul]
    norm_num
  have h := aff_sq n k i A B
  rw [e1,e2,e3] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hm : MeasurableSet (cell n k) := meas_oc n (fun j => (k j:ℕ))
  have hL := ((RT_bdd n φ).L2.sub (L2v_cont (f := fun _ => v) continuous_const))
  have eq : ∀ x ∈ cell n k, A+B*x i = (RT n φ x - v) i := by
    intro x hx
    unfold A B a b RT
    rw [Pi.sub_apply,PW_in hx,ix_key]
    ring
  rw [setIntegral_congr_fun hm (f := fun x => (A+B*x i)^2) (g := fun x => ((RT n φ x - v) i)^2)
    (fun x hx => congrArg (·^2) (eq x hx))]
  exact setIntegral_mono_on ((hL.comp i).isq.mono_set (cell_Q _ _)) (hL.isq.mono_set (cell_Q _ _))
    hm fun x _ => Finset.single_le_sum (f := fun i => ((RT n φ x-v) i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem side_err {n : ℕ} (k : Cx n) (φ : Table) (v : V) (f : FH.Face) :
    wt n * (side φ (key k) f - f.dot v)^2 ≤ 4 * err (RT n φ) k v := by
  let i := (fc' f).1
  have h : |side φ (key k) f - f.dot v| ≤
      max |φ i (ix (key k)) - v i| |φ i (up (ix (key k)) i) - v i| := by
    have eg : f.dot v = FHE.sg (fc' f).2 * v (fc' f).1 := by
      cases f <;> simp [FH.Face.dot,FHE.sg,fc']
    rw [side,eg,← mul_sub,abs_mul]
    cases hf : (fc' f).2
    · simp only [FHE.sg, Bool.false_eq_true,↓reduceIte,abs_neg,abs_one,one_mul]
      exact le_max_left _ _
    · simp only [FHE.sg,↓reduceIte,abs_one,one_mul]
      exact le_max_right _ _
  rw [← sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (wt_pos n).le).trans
    (ends k φ v i)

#print axioms wt_ones
#print axioms ends
#print axioms side_err
end FH.QG.SH.VF
