/-
FH.HX_A1z: **Lemma A.1** as used by Parts H and I: for every root `r` of `V` in `(1/1200, 1/1000)` there are good local data (`A1_proof`), and
Theorem 0.1 from the inputs of Part H alone (`Theorem_0_1_from_v5`).
All numbers are checked by the kernel in exact integer arithmetic.
-/
import FH.HX_A1n
import FH.HX_A1o
import FH.HX_H20

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev
open scoped ComplexConjugate

lemma Wt0 (a b : Bool) : Wt false a b = OE.W0.run (tn (VV a) (VV b)) := rfl
lemma Wt1 (a b : Bool) : Wt true a b = OE.W1.run (tn (VV a) (VV b)) := rfl
lemma VVf : VV false = V2 := rfl
lemma VVt : VV true = V4 := rfl
lemma eeff : een false + een false = 2 * eN2 := by show eN2 + eN2 = _; ring
lemma eett : een true + een true = 2 * eN4 := by show eN4 + eN4 = _; ring
lemma eeft : een false + een true = eN2 + eN4 := rfl
/-- from the integers to decimals -/
lemma dec {v l : ℝ} {q00 q01 q10 q11 : ℤ} {c0 c2 : ℝ} (h : |v + Sr⁻¹^3 * (1/4 * (q00:ℝ) + l * (1/4 * (q01:ℝ) + (q10:ℝ)) + l^2 * (q11:ℝ))| ≤ 1e-17) (hl : |l| ≤ 1/1000)
    (h0 : |Sr⁻¹^3 * (1/4 * (q00:ℝ)) - c0| ≤ 1e-19) (h1 : |Sr⁻¹^3 * (1/4 * (q01:ℝ) + (q10:ℝ))| ≤ 1e-19) (h2 : |Sr⁻¹^3 * (q11:ℝ) - c2| ≤ 1e-13) :
    |v + c0 + c2 * l^2| ≤ 2e-17 := by
  have l2 : l^2 ≤ 1/1000000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans (by norm_num)
  have e1 : |l * (Sr⁻¹^3 * (1/4 * (q01:ℝ) + (q10:ℝ)))| ≤ 1/1000 * 1e-19 := by rw [abs_mul]; exact mul_le_mul hl h1 (abs_nonneg _) (by norm_num)
  have e2 : |l^2 * (Sr⁻¹^3 * (q11:ℝ) - c2)| ≤ 1/1000000 * 1e-13 := by rw [abs_mul, abs_of_nonneg (sq_nonneg l)]; exact mul_le_mul l2 h2 (abs_nonneg _) (by norm_num)
  have e : v + c0 + c2 * l^2 = (v + Sr⁻¹^3 * (1/4 * (q00:ℝ) + l * (1/4 * (q01:ℝ) + (q10:ℝ)) + l^2 * (q11:ℝ))) - (Sr⁻¹^3 * (1/4 * (q00:ℝ)) - c0) - l * (Sr⁻¹^3 * (1/4 * (q01:ℝ) + (q10:ℝ))) - l^2 * (Sr⁻¹^3 * (q11:ℝ) - c2) := by ring
  rw [e]; obtain ⟨a1, a2⟩ := abs_le.mp h; obtain ⟨b1, b2⟩ := abs_le.mp h0; obtain ⟨c1, c2'⟩ := abs_le.mp e1; obtain ⟨d1, d2⟩ := abs_le.mp e2
  rw [abs_le]; constructor <;> norm_num at * <;> linarith
section
variable {D : Local} {σ : ℝ} (hO : One D σ) (hr : |D.r / Real.sqrt 8| ≤ 1/1000)
include hO hr
theorem num22 {v : ℝ} (hv : D.vEnt false false false false = (v:ℂ)) : |v + (0.017385227159718358844555) + (0.07964518986753864471) * (D.r / Real.sqrt 8)^2| ≤ 2e-17 := by
  have h := val hO hr (a' := false) (b' := false) (a := false) (b := false) (Z0 := Z220) (Z1 := Z221) (by rw [eeff]; exact r220) (by rw [eeff]; exact r221) z220 z221
    (by have := w22; rw [Bool.and_eq_true] at this; exact this.1) (by have := w22; rw [Bool.and_eq_true] at this; exact this.2)
  rw [hv, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Wt0, Wt1, VVf, VVt] at h
  rw [q2200, q2201, q2210, q2211] at h
  refine dec h hr ?_ ?_ ?_ <;> (unfold Sr; rw [abs_le]; constructor <;> norm_num)
theorem num44 {v : ℝ} (hv : D.vEnt true true true true = (v:ℂ)) : |v + (0.023658560545560031321996) + (6.15544990911777412718) * (D.r / Real.sqrt 8)^2| ≤ 2e-17 := by
  have h := val hO hr (a' := true) (b' := true) (a := true) (b := true) (Z0 := Z440) (Z1 := Z441) (by rw [eett]; exact r440) (by rw [eett]; exact r441) z440 z441
    (by have := w44; rw [Bool.and_eq_true] at this; exact this.1) (by have := w44; rw [Bool.and_eq_true] at this; exact this.2)
  rw [hv, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Wt0, Wt1, VVf, VVt] at h
  rw [q4400, q4401, q4410, q4411] at h
  refine dec h hr ?_ ?_ ?_ <;> (unfold Sr; rw [abs_le]; constructor <;> norm_num)
theorem num24 {v : ℝ} (hv : D.vEnt false true false true = (v:ℂ)) : |v + (0.020501543517843856456235) + (201.09270923451122073841) * (D.r / Real.sqrt 8)^2| ≤ 2e-17 := by
  have h := val hO hr (a' := false) (b' := true) (a := false) (b := true) (Z0 := Z240) (Z1 := Z241) (by rw [eeft]; exact r240) (by rw [eeft]; exact r241) z240 z241
    (by have := w24; rw [Bool.and_eq_true] at this; exact this.1) (by have := w24; rw [Bool.and_eq_true] at this; exact this.2)
  rw [hv, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Wt0, Wt1, VVf, VVt] at h
  rw [q2400, q2401, q2410, q2411] at h
  refine dec h hr ?_ ?_ ?_ <;> (unfold Sr; rw [abs_le]; constructor <;> norm_num)
theorem numJ {v : ℝ} (hv : D.vEnt true false false true = (v:ℂ)) : |v + (0.000000000000000000000000) + (200.96937962781083798100) * (D.r / Real.sqrt 8)^2| ≤ 2e-17 := by
  have h := val hO hr (a' := true) (b' := false) (a := false) (b := true) (Z0 := Z240) (Z1 := Z241) (by rw [eeft]; exact r240) (by rw [eeft]; exact r241) z240 z241
    (by have := w42; rw [Bool.and_eq_true] at this; exact this.1) (by have := w42; rw [Bool.and_eq_true] at this; exact this.2)
  rw [hv, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Wt0, Wt1, VVf, VVt] at h
  rw [qJ00, qJ01, qJ10, qJ11] at h
  refine dec h hr ?_ ?_ ?_ <;> (unfold Sr; rw [abs_le]; constructor <;> norm_num)
end
/-- **Lemma A.1** -/
theorem A1_proof : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r := by
  rintro r ⟨r1, r2, d, hd, v22, v44, v24, v42, s22, s44, s24, s42, hV⟩
  obtain ⟨τ', σ, ht, H⟩ := one d hd
  have hr : |r / Real.sqrt 8| ≤ 1/1000 := by
    have s8 : (1:ℝ) ≤ Real.sqrt 8 := Real.one_le_sqrt.mpr (by norm_num)
    have r0 : 0 < r := by linarith
    rw [abs_of_nonneg (by positivity)]; exact (div_le_self r0.le s8).trans r2.le
  obtain ⟨ds, hds, ds1, ds2⟩ := (H r 0 0 0 0).dval
  let J := ((mkD d τ' r 0 0 0 0).vEnt true false false true).re
  have hO := H r v22 (v24 - v22) J ds
  have e22 := sec_vEnt d τ' r v22 (v24 - v22) J ds hO ht s22
  have e44 := sec_vEnt d τ' r v22 (v24 - v22) J ds hO ht s44
  have e24 := sec_vEnt d τ' r v22 (v24 - v22) J ds hO ht s24
  have e42 := sec_vEnt d τ' r v22 (v24 - v22) J ds hO ht s42
  have sy : v42 = v24 := by
    have := vEnt_sw hO true false true false
    rw [e42, e24] at this; exact_mod_cast this
  have eJ : (mkD d τ' r v22 (v24 - v22) J ds).vEnt true false false true = (J : ℂ) := by
    have h1 := vEnt_conj (D := mkD d τ' r v22 (v24 - v22) J ds) true false false true
    rw [← vEnt_sw hO true false false true] at h1
    exact (Complex.conj_eq_iff_re.mp h1).symm
  have n22 := abs_le.mp (num22 hO hr e22)
  have n44 := abs_le.mp (num44 hO hr e44)
  have n24 := abs_le.mp (num24 hO hr e24)
  have nJ := abs_le.mp (numJ hO hr eJ)
  have hV' : v44 = 2 * v24 - v22 := by linarith
  rw [hV'] at n44
  generalize ((mkD d τ' r v22 (v24 - v22) J ds).r / Real.sqrt 8)^2 = x at *
  refine ⟨mkD d τ' r v22 (v24 - v22) J ds, ?_, rfl⟩
  exact {
    root := ⟨r1, r2⟩
    τpos := one_pos
    unit2 := hO.unit2
    unit4 := hO.unit4
    orth := hO.orth
    two := hO.two
    four := hO.four
    eig2 := hO.eig2
    eig4 := hO.eig4
    herm := hRaw_herm o1 ()
    gap := hO.gap
    dval := hds
    dbound := ⟨ds1, ds2⟩
    diag := fun a b => by
      cases a <;> cases b
      · rw [e22]; congr 1; show v22 = v22 + (v24 - v22) * _; simp
      · rw [e24]; congr 1; show v24 = v22 + (v24 - v22) * _; simp
      · rw [e42, sy]; congr 1; show v24 = v22 + (v24 - v22) * _; simp
      · rw [e44, hV']; congr 1; show 2 * v24 - v22 = v22 + (v24 - v22) * _; simp; ring
    exch := eJ
    Jval := by
      show -2.0658118e-5 < J ∧ J < -2.0658117e-5
      obtain ⟨a1, a2⟩ := n22; obtain ⟨b1, b2⟩ := n44; obtain ⟨c1, c2⟩ := n24; obtain ⟨d1, d2⟩ := nJ
      constructor <;> norm_num at * <;> linarith }
/-- **Theorem 0.1** from H.1, H.14, H.15, H.16 for `H_μ` and H.15 for `H_X` -/
theorem Theorem_0_1_from_v5 (hp : ∃ K L0, H_15_pure K L0) (h : ∀ D : Local, D.Good → LeftH4 D) : FH.A.Theorem_0_1 := Theorem_0_1_from_v4 A1_proof hp h
end FH.HX
#print axioms FH.HX.A1_proof
#print axioms FH.HX.Theorem_0_1_from_v5
