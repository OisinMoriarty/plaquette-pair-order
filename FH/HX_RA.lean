/-
FH.HX_RA: **the equation of Lemma A.1 has a root** (`exists_root : ∃ r, FH.A.IsRoot r`), so Theorem 0.1 as stated in Lean is not empty.
Ground vectors exist (`exists_loc`), the entries (A3) are quadratic polynomials in `r` (`vpoly`), and `V` changes sign on `(1/1200, 1/1000)`.
-/
import FH.HX_A1z
import Mathlib.Topology.Order.IntermediateValue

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

/-! ## Ground vectors exist and can be taken real -/
lemma h0_RM : RM (hRaw o1 ()) := by
  have star : ∀ {A : Matrix U1 U1 ℂ}, RM A → RM Aᴴ := fun {A} h s t => by rw [conjTranspose_apply, Complex.star_def, h, h]
  have hop : ∀ m k, RM ((cOp o1 () m)ᴴ * cOp o1 () k) := fun m k => (star (cOp_RM _ _ _)).mul (cOp_RM _ _ _)
  have e : hRaw o1 () = (-1:ℂ) • (∑ j : ZMod 4, ∑ σ : Bool, ((cOp o1 () (j,σ))ᴴ * cOp o1 () (j+1,σ) + ((cOp o1 () (j,σ))ᴴ * cOp o1 () (j+1,σ))ᴴ))
      + (2:ℂ) • ∑ j : ZMod 4, ((cOp o1 () (j,true))ᴴ * cOp o1 () (j,true)) * ((cOp o1 () (j,false))ᴴ * cOp o1 () (j,false)) := by unfold hRaw; rw [neg_one_smul]
  rw [e]
  exact (RM.smul (by simp) (RM.sum _ fun j => RM.sum _ fun σ => (hop _ _).add (star (hop _ _)))).add (RM.smul (Complex.conj_ofNat 2) (RM.sum _ fun j => (hop _ _).mul (hop _ _)))
lemma real_low (N : ℕ) {x : Vec U1} (hx : SN N x) (hx0 : x ≠ 0) : ∃ (E : ℝ) (φ : Finset (Unit × LMode) → ℝ), FH.A.Lowest (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) E ∧
    (fun S => (φ S : ℂ)) ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) E ∧ ∑ S, φ S ^ 2 = 1 := by
  have hb : SNs N ≠ ⊥ := fun h => hx0 (by have : x ∈ SNs N := hx; rwa [h, Submodule.mem_bot] at this)
  obtain ⟨l, v, h1, h2, h3, h4⟩ := low_eig (hRaw_herm o1 ()) (h0_inv N) hb
  -- a real eigenvector
  have key : ∃ w : U1 → ℝ, (∃ s, w s ≠ 0) ∧ SN N (WithLp.toLp 2 fun s => (w s : ℂ)) ∧ act (hRaw o1 ()) (WithLp.toLp 2 fun s => (w s : ℂ)) = (l:ℂ) • WithLp.toLp 2 fun s => (w s : ℂ) := by
    have hs : ∀ s, ∑ t, hRaw o1 () s t * v t = (l:ℂ) * v s := fun s => by
      have := congrFun (congrArg (fun u : Vec U1 => (u : U1 → ℂ)) h3) s
      have h' : act (hRaw o1 ()) v s = (l:ℂ) * v s := this
      rwa [act_apply] at h'
    have hr : ∀ s t, hRaw o1 () s t = (((hRaw o1 () s t).re : ℝ) : ℂ) := fun s t => (Complex.conj_eq_iff_re.mp (h0_RM s t)).symm
    have re : ∀ s, ∑ t, (hRaw o1 () s t).re * (v t).re = l * (v s).re := fun s => by
      have := congrArg Complex.re (hs s); rw [Complex.re_sum, Complex.re_ofReal_mul] at this; rw [← this]
      exact Finset.sum_congr rfl fun t _ => by rw [hr s t, Complex.re_ofReal_mul, Complex.ofReal_re]
    have im : ∀ s, ∑ t, (hRaw o1 () s t).re * (v t).im = l * (v s).im := fun s => by
      have := congrArg Complex.im (hs s); rw [Complex.im_sum, Complex.im_ofReal_mul] at this; rw [← this]
      exact Finset.sum_congr rfl fun t _ => by rw [hr s t, Complex.im_ofReal_mul, Complex.ofReal_re]
    have fin : ∀ w : U1 → ℝ, (∀ s, ∑ t, (hRaw o1 () s t).re * w t = l * w s) → act (hRaw o1 ()) (WithLp.toLp 2 fun s => (w s : ℂ)) = (l:ℂ) • WithLp.toLp 2 fun s => (w s : ℂ) := fun w h => by
      ext s; rw [act_apply]; show ∑ t, hRaw o1 () s t * (w t : ℂ) = (l:ℂ) * (w s : ℂ)
      rw [← Complex.ofReal_mul, ← h s]; push_cast; exact Finset.sum_congr rfl fun t _ => by rw [← hr s t]
    have vn : v ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
    by_cases hz : ∃ s, (v s).re ≠ 0
    · exact ⟨fun s => (v s).re, hz, fun s h => h1 s fun h0 => h (by show (((v s).re : ℝ):ℂ) = 0; rw [h0]; simp), fin _ re⟩
    · push_neg at hz
      refine ⟨fun s => (v s).im, ?_, fun s h => h1 s fun h0 => h (by show (((v s).im : ℝ):ℂ) = 0; rw [h0]; simp), fin _ im⟩
      by_contra hc; push_neg at hc; exact vn (by ext s; exact Complex.ext (hz s) (hc s))
  obtain ⟨w, ⟨s0, hs0⟩, w1, w2⟩ := key
  set M := ∑ s, w s ^ 2 with hM
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s0, Finset.mem_univ _, by positivity⟩
  set c := (Real.sqrt M)⁻¹ with hc
  have c0 : c ≠ 0 := by rw [hc]; exact inv_ne_zero (Real.sqrt_pos.mpr M0).ne'
  have c2 : c^2 * M = 1 := by rw [hc, inv_pow, Real.sq_sqrt M0.le, inv_mul_cancel₀ M0.ne']
  have tv : tw (fun S => ((c * w (cfg S) : ℝ):ℂ)) = (c:ℂ) • WithLp.toLp 2 fun s => (w s : ℂ) := by
    ext s; show ((c * w (cfg (cfg.symm s)) : ℝ):ℂ) = (c:ℂ) * (w s : ℂ); rw [Equiv.apply_symm_apply]; push_cast; rfl
  have mem : (fun S => ((c * w (cfg S) : ℝ) : ℂ)) ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) l := by
    rw [eig_tw, tv]; exact ⟨(SNs N).smul_mem _ w1, by rw [act_vsmul, w2, smul_comm]⟩
  refine ⟨l, fun S => c * w (cfg S), ⟨⟨_, mem, fun h => hs0 ?_⟩, ?_⟩, mem, ?_⟩
  · have := congrFun h (cfg.symm s0)
    have h' : ((c * w (cfg (cfg.symm s0)) : ℝ):ℂ) = 0 := this
    rw [Equiv.apply_symm_apply] at h'
    exact (mul_eq_zero.mp (by exact_mod_cast h')).resolve_left c0
  · rintro E ⟨u, hu, hu0⟩
    obtain ⟨u1, u2⟩ := (eig_tw N E u).mp hu
    have g := h4 _ u1
    have e : (ev (tw u) (hRaw o1 ())).re = E * ‖tw u‖^2 := by unfold ev; rw [u2, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
    rw [e] at g
    have : tw u ≠ 0 := fun h => hu0 (by have := congrArg twi h; rw [twi_tw] at this; rw [this]; rfl)
    exact le_of_mul_le_mul_right g (by positivity)
  · rw [← c2, hM, Finset.mul_sum, ← Equiv.sum_comp cfg]; exact Finset.sum_congr rfl fun S _ => mul_pow _ _ _
lemma vt_ne {V : T} (h : |‖vt V‖^2 - 1| ≤ A1.dl) : vt V ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h; have := A1.dl_le; have := (abs_le.mp h).1; norm_num at *; linarith
/-- the data `Loc.OK` exist -/
theorem exists_loc : ∃ d : FH.A.Loc, d.OK := by
  obtain ⟨E2, φ2, a1, a2, a3⟩ := real_low 2 SN2 (vt_ne (vt_n wfV2 ckN2))
  obtain ⟨E4, φ4, b1, b2, b3⟩ := real_low 4 SN4 (vt_ne (vt_n wfV4 ckN4))
  exact ⟨⟨E2, E4, fun a => if a then φ4 else φ2⟩, a1, b1, a2, b2, fun a => by cases a; exact a3; exact b3⟩

/-! ## The entries as functions of `r` -/
section
variable (d : FH.A.Loc) (τ' : ℝ)
/-- data with parameter `r` only -/
abbrev Dr (r : ℝ) : Local := mkD d τ' r 0 0 0 0
/-- from an entry of FH.I_Model to one of FH.A_Model -/
theorem vEnt_sec {σ r : ℝ} (hO : One (Dr d τ' r) σ) {a' b' a b : Bool} (hs : sgn2 τ' a' b' * sgn2 τ' a b = 1) {v : ℝ}
    (h : (Dr d τ' r).vEnt a' b' a b = (v : ℂ)) : FH.A.SecOrd d r a' b' a b v := by
  have hb : ∀ a b, bv (Dr d τ' r) a b = ((sgn2 τ' a b : ℝ):ℂ) • tb (FH.A.WW FH.A.l2 r 0 1 *ᵥ FH.A.two d a b) := fun a b => by
    unfold bv; rw [tb_two, act_vsmul, act_tb]; congr 2; exact congrArg (· *ᵥ _) (t2_W r)
  have s0 : sgn2 τ' a b ≠ 0 := right_ne_zero_of_mul (by rw [hs]; exact one_ne_zero)
  set y := act (Rp2 (Dr d τ' r)) (bv (Dr d τ' r) a b) with hy
  let z : M2 → ℂ := fun S => ((sgn2 τ' a b)⁻¹ : ℝ) * y (cf2 S)
  have tz : tb z = (((sgn2 τ' a b)⁻¹ : ℝ):ℂ) • y := by ext s; show _ * y (cf2 (cf2.symm s)) = _ * y s; rw [Equiv.apply_symm_apply]
  have ti : ∀ p q : M2 → ℂ, tb p = tb q → p = q := fun p q h => by
    funext S; have := congrFun (congrArg (fun u : Vec Bq => (u : Bq → ℂ)) h) (cf2 S)
    have h' : p (cf2.symm (cf2 S)) = q (cf2.symm (cf2 S)) := this
    rwa [Equiv.symm_apply_apply] at h'
  refine ⟨z, ti _ _ ?_, ?_⟩
  · rw [← t2_A d τ' r 0 0 0 0, ← act_tb, tz, act_vsmul, hy, A_bv hO, hb, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ s0]; simp
  · have hv := vEnt_R (D := Dr d τ' r) a' b' a b
    rw [h, ← hy, hb a' b', inner_smul_left, Complex.conj_ofReal] at hv
    rw [hv, ← inner_tb, tz, inner_smul_right]
    have : (sgn2 τ' a b)⁻¹ = sgn2 τ' a' b' := (eq_inv_of_mul_eq_one_left hs).symm
    rw [this]
/-- the entries are quadratic polynomials in `r` -/
theorem vpoly (a' b' a b : Bool) : ∃ c0 c1 c2 : ℝ, ∀ r, ((Dr d τ' r).vEnt a' b' a b).re = c0 + c1 * r + c2 * r^2 := by
  obtain ⟨X, Y, hb⟩ : ∃ X Y : Bool → Bool → Vec Bq, ∀ r a b, bv (Dr d τ' r) a b = X a b + (r:ℂ) • Y a b := by
    refine ⟨fun a b => (1/4:ℂ) • act (OE.W0.den Local.o2 dc2) (tp (lvv (Dr d τ' 0) a) (lvv (Dr d τ' 0) b)),
      fun a b => (((Real.sqrt 8)⁻¹ : ℝ):ℂ) • act (OE.W1.den Local.o2 dc2) (tp (lvv (Dr d τ' 0) a) (lvv (Dr d τ' 0) b)), fun r a b => ?_⟩
    show act (Wop Local.o2 r false true) (tp (lvv (Dr d τ' 0) a) (lvv (Dr d τ' 0) b)) = _
    rw [den_W, act_add, act_smul, act_smul, smul_smul, ← Complex.ofReal_mul, show r * (Real.sqrt 8)⁻¹ = r / Real.sqrt 8 from (div_eq_mul_inv _ _).symm]
  let R := Rp2 (Dr d τ' 0)
  refine ⟨-(inner ℂ (X a' b') (act R (X a b)) : ℂ).re, -((inner ℂ (X a' b') (act R (Y a b)) : ℂ).re + (inner ℂ (Y a' b') (act R (X a b)) : ℂ).re), -(inner ℂ (Y a' b') (act R (Y a b)) : ℂ).re, fun r => ?_⟩
  rw [vEnt_R, hb, hb, show Rp2 (Dr d τ' r) = R from rfl, act_vadd, act_vsmul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
  simp only [Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul]; ring
lemma vEnt_real {D : Local} (a b : Bool) : D.vEnt a b a b = ((D.vEnt a b a b).re : ℂ) := (Complex.conj_eq_iff_re.mp (vEnt_conj a b a b)).symm
/-- `V(r)` -/
def Vr (r : ℝ) : ℝ := ((Dr d τ' r).vEnt false false false false).re + ((Dr d τ' r).vEnt true true true true).re - ((Dr d τ' r).vEnt false true false true).re - ((Dr d τ' r).vEnt true false true false).re
lemma Vpoly : ∃ c0 c1 c2 : ℝ, ∀ r, Vr d τ' r = c0 + c1 * r + c2 * r^2 := by
  obtain ⟨a0, a1, a2, a⟩ := vpoly d τ' false false false false
  obtain ⟨b0, b1, b2, b⟩ := vpoly d τ' true true true true
  obtain ⟨c0, c1, c2, c⟩ := vpoly d τ' false true false true
  obtain ⟨e0, e1, e2, e⟩ := vpoly d τ' true false true false
  exact ⟨a0 + b0 - c0 - e0, a1 + b1 - c1 - e1, a2 + b2 - c2 - e2, fun r => by unfold Vr; rw [a, b, c, e]; ring⟩
variable {d τ'} {σ : ℝ} (ht : τ' = 1 ∨ τ' = -1) (H : ∀ r v0 f Js ds, One (mkD d τ' r v0 f Js ds) σ)
include ht H
lemma sgn_mul_self (a b : Bool) : sgn2 τ' a b * sgn2 τ' a b = 1 := by unfold sgn2; rcases ht with rfl | rfl <;> cases a <;> cases b <;> norm_num
lemma isV_Vr (r : ℝ) : FH.A.IsV d r (Vr d τ' r) :=
  ⟨_, _, _, _, vEnt_sec d τ' (H r 0 0 0 0) (sgn_mul_self ht H _ _) (vEnt_real _ _), vEnt_sec d τ' (H r 0 0 0 0) (sgn_mul_self ht H _ _) (vEnt_real _ _),
    vEnt_sec d τ' (H r 0 0 0 0) (sgn_mul_self ht H _ _) (vEnt_real _ _), vEnt_sec d τ' (H r 0 0 0 0) (sgn_mul_self ht H _ _) (vEnt_real _ _), rfl⟩
lemma Vr_of_isV {r V : ℝ} (h : FH.A.IsV d r V) : V = Vr d τ' r := by
  obtain ⟨v22, v44, v24, v42, s22, s44, s24, s42, hV⟩ := h
  have hO := H r 0 0 0 0
  unfold Vr
  rw [sec_vEnt d τ' r 0 0 0 0 hO ht s22, sec_vEnt d τ' r 0 0 0 0 hO ht s44, sec_vEnt d τ' r 0 0 0 0 hO ht s24, sec_vEnt d τ' r 0 0 0 0 hO ht s42]
  simpa using hV
lemma r_small {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1/1000) : |r / Real.sqrt 8| ≤ 1/1000 := by
  have s8 : (1:ℝ) ≤ Real.sqrt 8 := Real.one_le_sqrt.mpr (by norm_num)
  rw [abs_of_nonneg (by positivity)]; exact (div_le_self h0 s8).trans h1
lemma r_sq (r : ℝ) : (r / Real.sqrt 8)^2 = r^2 / 8 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
/-- `V` within `1e-16` -/
lemma Vr_num {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1/1000) : |Vr d τ' r + (0.017385227159718358844555 + 0.023658560545560031321996 - 2 * 0.020501543517843856456235) - (2 * 201.09270923451122073841 - 0.07964518986753864471 - 6.15544990911777412718) * (r^2/8)| ≤ 1e-16 := by
  have hO := H r 0 0 0 0
  have hr : |(Dr d τ' r).r / Real.sqrt 8| ≤ 1/1000 := r_small ht H h0 h1
  have a := num22 hO hr (vEnt_real false false)
  have b := num44 hO hr (vEnt_real true true)
  have c := num24 hO hr (vEnt_real false true)
  have sw : ((Dr d τ' r).vEnt true false true false).re = ((Dr d τ' r).vEnt false true false true).re := by rw [vEnt_sw hO]
  rw [show (Dr d τ' r).r = r from rfl, r_sq ht H] at a b c
  unfold Vr; rw [sw]
  obtain ⟨a1, a2⟩ := abs_le.mp a; obtain ⟨b1, b2⟩ := abs_le.mp b; obtain ⟨c1, c2⟩ := abs_le.mp c
  generalize ((Dr d τ' r).vEnt false false false false).re = p at *
  generalize ((Dr d τ' r).vEnt true true true true).re = q at *
  generalize ((Dr d τ' r).vEnt false true false true).re = s at *
  generalize r^2/8 = x at *
  rw [abs_le]; constructor <;> norm_num at * <;> linarith
lemma V_lo : Vr d τ' (1/1200) < 0 := by
  have h := (abs_le.mp (Vr_num ht H (r := 1/1200) (by norm_num) (by norm_num))).2; norm_num at h; linarith
lemma V_hi : 0 < Vr d τ' (1/1000) := by
  have h := (abs_le.mp (Vr_num ht H (r := 1/1000) (by norm_num) le_rfl)).1; norm_num at h; linarith
lemma root_ex : ∃ r, 1/1200 < r ∧ r < 1/1000 ∧ Vr d τ' r = 0 := by
  obtain ⟨c0, c1, c2, h⟩ := Vpoly d τ'
  have ct : Continuous (Vr d τ') := by rw [show Vr d τ' = fun r => c0 + c1 * r + c2 * r^2 from funext h]; fun_prop
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Icc (by norm_num : (1/1200:ℝ) ≤ 1/1000) ct.continuousOn ⟨(V_lo ht H).le, (V_hi ht H).le⟩
  refine ⟨r, lt_of_le_of_ne r1 fun e => ?_, lt_of_le_of_ne r2 fun e => ?_, hr⟩
  · rw [← e] at hr; exact (V_lo ht H).ne hr
  · rw [e] at hr; exact (V_hi ht H).ne' hr
end
/-- **the root of Lemma A.1 exists** -/
theorem exists_root : ∃ r, FH.A.IsRoot r := by
  obtain ⟨d, hd⟩ := exists_loc
  obtain ⟨τ', σ, ht, H⟩ := one d hd
  obtain ⟨r, r1, r2, h⟩ := root_ex ht H
  exact ⟨r, r1, r2, d, hd, h ▸ isV_Vr ht H r⟩
/-- good local data exist -/
theorem exists_good : ∃ D : Local, D.Good := by
  obtain ⟨r, hr⟩ := exists_root
  obtain ⟨D, hD, -⟩ := A1_proof r hr
  exact ⟨D, hD⟩
end FH.HX
#print axioms FH.HX.exists_root
#print axioms FH.HX.exists_good
