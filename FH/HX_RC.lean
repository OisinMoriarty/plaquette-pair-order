/-
FH.HX_RC: Lemma A.1, items 3-5 for `FH.A.Loc`: the unique zero of `V`, its digits, `J_*`, `v_0`, `f`.
-/
import FH.HX_RA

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

section
variable {d : FH.A.Loc} {τ' σ : ℝ} (ht : τ' = 1 ∨ τ' = -1) (H : ∀ r v0 f Js ds, One (mkD d τ' r v0 f Js ds) σ)
include ht H
lemma r_small' {r : ℝ} (h : |r| ≤ 1/1000) : |r / Real.sqrt 8| ≤ 1/1000 := by
  have s8 : (1:ℝ) ≤ Real.sqrt 8 := Real.one_le_sqrt.mpr (by norm_num)
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < Real.sqrt 8)]; exact (div_le_self (abs_nonneg _) s8).trans h
lemma sw_re (r : ℝ) : ((Dr d τ' r).vEnt true false true false).re = ((Dr d τ' r).vEnt false true false true).re := by rw [vEnt_sw (H r 0 0 0 0)]
/-- `V` within `1e-16`, both signs of `r` -/
lemma Vr_num' {r : ℝ} (h : |r| ≤ 1/1000) : |Vr d τ' r + (0.017385227159718358844555 + 0.023658560545560031321996 - 2 * 0.020501543517843856456235) - (2 * 201.09270923451122073841 - 0.07964518986753864471 - 6.15544990911777412718) * (r^2/8)| ≤ 1e-16 := by
  have hO := H r 0 0 0 0
  have hr : |(Dr d τ' r).r / Real.sqrt 8| ≤ 1/1000 := r_small' ht H h
  have a := num22 hO hr (vEnt_real false false)
  have b := num44 hO hr (vEnt_real true true)
  have c := num24 hO hr (vEnt_real false true)
  rw [show (Dr d τ' r).r = r from rfl, r_sq ht H] at a b c
  unfold Vr; rw [sw_re ht H]
  obtain ⟨a1, a2⟩ := abs_le.mp a; obtain ⟨b1, b2⟩ := abs_le.mp b; obtain ⟨c1, c2⟩ := abs_le.mp c
  generalize ((Dr d τ' r).vEnt false false false false).re = p at *
  generalize ((Dr d τ' r).vEnt true true true true).re = q at *
  generalize ((Dr d τ' r).vEnt false true false true).re = s at *
  generalize r^2/8 = x at *
  rw [abs_le]; constructor <;> norm_num at * <;> linarith
/-- the zero is unique in the interval -/
lemma root_uniq {r r' : ℝ} (h1 : 1/1200 < r) (h2 : r < 1/1000) (h1' : 1/1200 < r') (h2' : r' < 1/1000) (h : Vr d τ' r = 0) (h' : Vr d τ' r' = 0) : r = r' := by
  obtain ⟨c0, c1, c2, P⟩ := Vpoly d τ'
  have a := Vr_num' ht H (r := 1/1000) (by rw [abs_of_pos (by norm_num)])
  have b := Vr_num' ht H (r := -(1/1000)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  have c := Vr_num' ht H (r := 0) (by norm_num)
  rw [P] at a b c h h'
  obtain ⟨a1, a2⟩ := abs_le.mp a; obtain ⟨b1, b2⟩ := abs_le.mp b; obtain ⟨e1, e2⟩ := abs_le.mp c
  norm_num at a1 a2 b1 b2 e1 e2
  have k1 : -1e-3 ≤ c1 := by linarith
  have k2 : 40 ≤ c2 := by linarith
  have k3 : (r - r') * (c1 + c2 * (r + r')) = 0 := by linear_combination h - h'
  have k4 : 0 < c1 + c2 * (r + r') := by
    have : 40 * (1/1200 + 1/1200) ≤ c2 * (r + r') := mul_le_mul k2 (by linarith) (by norm_num) (by linarith)
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_right k4.ne')
/-- the digits of `r_*` -/
lemma root_num {r : ℝ} (h1 : 1/1200 < r) (h2 : r < 1/1000) (h : Vr d τ' r = 0) : 0.00090682904034 < r ∧ r < 0.00090682904041 := by
  have a := Vr_num' ht H (r := r) (by rw [abs_of_pos (by linarith)]; exact h2.le)
  rw [h] at a
  obtain ⟨a1, a2⟩ := abs_le.mp a
  constructor
  · by_contra hc; push_neg at hc
    have : r^2 ≤ 0.00090682904034^2 := pow_le_pow_left₀ (by linarith) hc 2
    norm_num at *; linarith
  · by_contra hc; push_neg at hc
    have : 0.00090682904041^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) hc 2
    norm_num at *; linarith
lemma J_real (r : ℝ) : (Dr d τ' r).vEnt true false false true = (((Dr d τ' r).vEnt true false false true).re : ℂ) := by
  have h1 := vEnt_conj (D := Dr d τ' r) true false false true
  rw [← vEnt_sw (H r 0 0 0 0) true false false true] at h1
  exact (Complex.conj_eq_iff_re.mp h1).symm
lemma isJ_J (r : ℝ) : FH.A.IsJ d r ((Dr d τ' r).vEnt true false false true).re :=
  vEnt_sec d τ' (H r 0 0 0 0) (by unfold sgn2; rcases ht with rfl | rfl <;> norm_num) (J_real ht H r)
/-- items 3-5 of Lemma A.1 -/
theorem items35 : (∃ a b c : ℝ, ∀ r, FH.A.IsV d r (a + b * r + c * r^2)) ∧ (∃ a b c : ℝ, ∀ r, FH.A.IsJ d r (a + b * r + c * r^2)) ∧
    ∃ rs : ℝ, 1/1200 < rs ∧ rs < 1/1000 ∧ FH.A.IsV d rs 0 ∧ (∀ r, 1/1200 < r → r < 1/1000 → FH.A.IsV d r 0 → r = rs) ∧
    0.00090682904034 < rs ∧ rs < 0.00090682904041 ∧ (∃ Js, FH.A.IsJ d rs Js ∧ -2.0658118e-5 < Js ∧ Js < -2.0658117e-5) ∧
    (∃ v0 f : ℝ, |v0| < 0.0174 ∧ |f| < 0.0032 ∧ ∀ a b : Bool, FH.A.SecOrd d rs a b a b (v0 + f * ((if a then 1 else 0) + (if b then 1 else 0)))) := by
  obtain ⟨c0, c1, c2, P⟩ := Vpoly d τ'
  obtain ⟨j0, j1, j2, Q⟩ := vpoly d τ' true false false true
  obtain ⟨rs, r1, r2, hr⟩ := root_ex ht H
  obtain ⟨r3, r4⟩ := root_num ht H r1 r2 hr
  refine ⟨⟨c0, c1, c2, fun r => P r ▸ isV_Vr ht H r⟩, ⟨j0, j1, j2, fun r => Q r ▸ isJ_J ht H r⟩, rs, r1, r2, hr ▸ isV_Vr ht H rs,
    fun r h1 h2 h => root_uniq ht H h1 h2 r1 r2 (Vr_of_isV ht H h).symm hr, r3, r4, ⟨_, isJ_J ht H rs, ?_⟩, ?_⟩
  all_goals
    have hO := H rs 0 0 0 0
    have hs : |(Dr d τ' rs).r / Real.sqrt 8| ≤ 1/1000 := r_small' ht H (show |rs| ≤ 1/1000 by rw [abs_of_pos (show 0 < rs by linarith)]; exact r2.le)
    have l1 : 0.00090682904034^2 ≤ rs^2 := pow_le_pow_left₀ (by norm_num) r3.le 2
    have l2 : rs^2 ≤ 0.00090682904041^2 := pow_le_pow_left₀ (by linarith) r4.le 2
  · have j := numJ hO hs (J_real ht H rs)
    rw [show (Dr d τ' rs).r = rs from rfl, r_sq ht H] at j
    obtain ⟨j1, j2⟩ := abs_le.mp j
    generalize ((Dr d τ' rs).vEnt true false false true).re = J at *
    constructor <;> norm_num at * <;> linarith
  · have a := num22 hO hs (vEnt_real false false)
    have c := num24 hO hs (vEnt_real false true)
    have S : ∀ a b, FH.A.SecOrd d rs a b a b ((Dr d τ' rs).vEnt a b a b).re := fun a b => vEnt_sec d τ' hO (sgn_mul_self ht H _ _) (vEnt_real _ _)
    have sw := sw_re ht H rs
    unfold Vr at hr
    rw [show (Dr d τ' rs).r = rs from rfl, r_sq ht H] at a c
    obtain ⟨a1, a2⟩ := abs_le.mp a; obtain ⟨c1, c2⟩ := abs_le.mp c
    have s22 := S false false; have s24 := S false true; have s42 := S true false; have s44 := S true true
    clear S
    generalize ((Dr d τ' rs).vEnt false false false false).re = p at *
    generalize ((Dr d τ' rs).vEnt true true true true).re = q at *
    generalize ((Dr d τ' rs).vEnt false true false true).re = s at *
    generalize ((Dr d τ' rs).vEnt true false true false).re = s' at *
    refine ⟨p, s - p, ?_, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> norm_num at * <;> linarith
    · rw [abs_lt]; constructor <;> norm_num at * <;> linarith
    · intro a b
      cases a <;> cases b
      · convert s22 using 1; norm_num
      · convert s24 using 1; norm_num
      · convert s42 using 1; norm_num; linarith
      · convert s44 using 1; norm_num; linarith
end
end FH.HX
#print axioms FH.HX.items35
