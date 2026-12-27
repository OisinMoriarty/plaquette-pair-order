/-
FH.HX_SB: **Corollary H.22(b)** ((H48)) from H.14, H.15, H.16 and H.18.
`H_19_pt`: Lemma H.19 at one point `(ε, L, β, μ)` (the proof of FH.HX_H19). `H_22_pt`: (H48) at one pair of slopes. `H_22b_of`: the statement `H_22b` of FH.H_Stmt.
-/
import FH.HX_H19
import FH.HX_H18

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section M
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 4000000 in
/-- **Lemma H.19** at one point -/
theorem H_19_pt (CT3 : ℝ) : ∃ (C e3 : ℝ) (L0 : ℕ), 0 ≤ C ∧ 0 < e3 ∧ e3 ≤ 1 ∧ 4 ≤ L0 ∧ ∀ ε, 0 < ε → ε ≤ e3 → ∀ (L : ℕ) (_ : NeZero L), Even L → L0 ≤ L → ∀ β, Nn L ≤ β → ∀ μ, |μ| ≤ 1 →
    PrS β (Hmu D L ε μ) 1 ≤ 2 * (1 + 1) * Real.exp (-(β * uStar D ε * (1:ℕ))) →
    (gib β (Hmu D L ε μ) (HI.fcal (Pop D.bF) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0)).re ≤ ((Nn L)^4)⁻¹ →
    VarQ D L β ε μ + Gcost D L β ε μ ≤ CT3 → ∃ ψ E a, H46 D C ε μ β L ψ E a := by
  obtain ⟨C3, e3, c3, he3, -, h3⟩ := H_3_proof hD
  have gp := g_pos hD
  set C3' := C3 + 1
  set V := max CT3 1 with hV
  have V1 : 1 ≤ V := le_max_right _ _
  refine ⟨10 * C3' + 10 * V, min e3 1, 4 + ⌈640 / D.g⌉₊, by positivity, by positivity, min_le_right _ _, by omega, ?_⟩
  intro ε h0 hl L nz hev hL β b1 μ hμ f14 f15 f16
  have l3 := hl.trans (min_le_left _ _); have le1 := hl.trans (min_le_right _ _)
  have hN := Nn_pos (L := L)
  have hN1 := N1 (L := L) (by omega)
  have Lr : (4:ℝ) + ⌈640 / D.g⌉₊ ≤ L := by exact_mod_cast hL
  have q3 := Nat.le_ceil (640 / D.g)
  have q3' : (0:ℝ) ≤ ⌈640/D.g⌉₊ := Nat.cast_nonneg _
  have L4 : (4:ℝ) ≤ L := by linarith
  have NL : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have n3 : 640 / D.g ≤ Nn L := by linarith
  have n4 : 4 ≤ Nn L := by linarith
  have βp : 0 < β := hN.trans_le b1
  have hH := Hmu_herm D L ε μ
  set H := Hmu D L ε μ with hHd
  set g := gs H with hg
  have f3 := (h3 ε h0 l3 L nz hev (by omega) μ hμ).2.2 β βp
  rw [← hHd] at f3
  set x := (gib β H (Qop L)).re with hx
  -- the four pieces
  set T1 := H + (-(g:ℂ)) • 1 with hT1
  set T2 := Qop L * Qop L + ((-(2*x) : ℝ):ℂ) • Qop L + ((x^2 : ℝ):ℂ) • 1 with hT2
  set T3 : FOp L := diagonal fun s => if ((1:ℕ):ℝ) ≤ |spinS L s| then 1 else 0 with hT3
  set T4 := lowP (bp D.bF 0 : FOp L) with hT4
  have G1 : (gib β H T1).re ≤ C3' * Nn L / β := by
    rw [hT1, gib_add, gib_smul, gib_one hH, Complex.add_re, mul_one, Complex.neg_re, Complex.ofReal_re]
    have : C3 * Nn L / β ≤ C3' * Nn L / β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp only [C3']; linarith) hN.le) βp.le
    linarith
  have G2 : (gib β H T2).re ≤ V := by
    have e : (gib β H T2).re = VarQ D L β ε μ := by
      rw [hT2, gib_add, gib_add, gib_smul, gib_smul, gib_one hH, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hx]
      show _ = (gib β H (Qop L * Qop L)).re - x^2
      simp; ring
    have g0 : 0 ≤ Gcost D L β ε μ := Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact le_rfl
      · refine div_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have := dG_eq hH β (npt D L β ε μ p); unfold dG at this; rw [this]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => mul_nonneg (gw_pos hH β i).le (sq_nonneg _)
    rw [e]; exact (by linarith : VarQ D L β ε μ ≤ CT3).trans (le_max_left _ _)
  have G3 : (gib β H T3).re ≤ 1/10 := by
    refine (le_of_eq ?_).trans (f14.trans ?_)
    · unfold PrS; rfl
    · have u : 5 ≤ β * uStar D ε := by
        have a : D.g / 128 ≤ uStar D ε := by
          unfold uStar; refine div_le_div_of_nonneg_left gp.le (by positivity) ?_
          have : ε^2 ≤ 1 := pow_le_one₀ h0.le le1
          linarith
        have b : 5 = 640 / D.g * (D.g / 128) := by field_simp; norm_num
        rw [b]; exact mul_le_mul (n3.trans b1) a (by positivity) βp.le
      have e1 : Real.exp (-(β * uStar D ε * (1:ℕ))) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by push_cast; linarith)
      have e2 : Real.exp (-5) ≤ 1/40 := by
        rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
        have a := Real.add_one_le_exp (1:ℝ); have b : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        have c : (2.5:ℝ) ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        rw [b]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) c 5); norm_num
      exact (mul_le_mul_of_nonneg_left (e1.trans e2) (by norm_num)).trans (by norm_num)
  have G4 : (gib β H T4).re ≤ 1/20 := by
    refine (le_of_eq ?_).trans (f15.trans ?_)
    · rfl
    · rw [inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) n4 4); norm_num
  set al := β / (10 * C3' * Nn L) with hal
  have C3p : 0 < C3' := by simp only [C3']; linarith
  have alp : 0 < al := by positivity
  set T := (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + (2:ℝ) • T4 with hT
  have GT : (gib β H T).re < 1 := by
    have e : T = (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + ((2:ℝ):ℂ) • T4 := by rw [hT]; congr 1
    rw [e, gib_add, gib_add, gib_add, gib_smul, gib_smul, gib_smul, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have a1 : al * (gib β H T1).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G1 alp.le).trans (le_of_eq ?_); rw [hal]; field_simp
    have a2 : (10 * V)⁻¹ * (gib β H T2).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G2 (by positivity)).trans (le_of_eq ?_); field_simp
    linarith
  obtain ⟨k, χ, ho, hs, hχ⟩ := jbasis hD hev ε μ
  obtain ⟨i, E, hE, hlt⟩ := pick hH ho hs (fun i => (hχ i).1) β GT
  have v1 := ho.1 i
  obtain ⟨a, b, hab⟩ := (hχ i).2.1
  set v := χ i
  have q : ∀ s, v s ≠ 0 → (qtot L s : ℂ) = ((((a:ℝ) + b)/2 - Nn L : ℝ):ℂ) := fun s hs => by
    obtain ⟨x1, x2⟩ := hab s hs
    have x1' : (cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (cnt ndn s : ℝ) = b := by exact_mod_cast x2
    unfold qtot; rw [x1', x2']
  have sp : ∀ s, v s ≠ 0 → spinS L s = (a:ℝ) - b := fun s hs => by
    obtain ⟨x1, x2⟩ := hab s hs
    have x1' : (cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (cnt ndn s : ℝ) = b := by exact_mod_cast x2
    unfold spinS; rw [x1', x2']
  set y := ((a:ℝ) + b)/2 - Nn L with hy
  have Qv := diag_ev v1 q
  have E1 : (ev v T1).re = E - g := by
    rw [hT1]; unfold ev; rw [act_add, act_smul, act_one, hE, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp; ring
  have E2 : (ev v T2).re = (y - x)^2 := by
    have : act (Qop L) v = (y:ℂ) • v := Qv.1
    rw [hT2]; unfold ev; rw [act_add, act_add, act_mul, this, act_vsmul, this, act_smul, this, act_smul, act_one]
    simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]
    have : ((y:ℂ) * ((y:ℂ) * (((1:ℝ):ℂ))^2) + ((-(2*x) : ℝ):ℂ) * ((y:ℂ) * (((1:ℝ):ℂ))^2) + ((x^2 : ℝ):ℂ) * (((1:ℝ):ℂ))^2) = (((y-x)^2 : ℝ):ℂ) := by push_cast; ring
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have E3 : (ev v T3).re = if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0 := by
    have := (diag_ev v1 (f := fun s => if ((1:ℕ):ℝ) ≤ |spinS L s| then 1 else 0) (z := if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) fun s hs => by show (if ((1:ℕ):ℝ) ≤ |spinS L s| then (1:ℂ) else 0) = _; rw [sp s hs, Nat.cast_one]).2
    rw [hT3, this]; split_ifs <;> simp
  have E4 := low_nn (bp D.bF 0 : FOp L) v
  have ge : 0 ≤ E - g := by
    have := gs_le H v v1; have e : (ev v H).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp
    rw [e] at this; linarith
  have eT : (ev v T).re = al * (E - g) + (10*V)⁻¹ * (y-x)^2 + (if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) + 2 * (ev v T4).re := by
    have e : T = (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + ((2:ℝ):ℂ) • T4 := by rw [hT]; congr 1
    rw [e, ← E1, ← E2, ← E3]; unfold ev
    rw [act_add, act_add, act_add, act_smul, act_smul, act_smul, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [eT] at hlt
  have r1 : 0 ≤ al * (E - g) := mul_nonneg alp.le ge
  have r2 : 0 ≤ (10*V)⁻¹ * (y-x)^2 := by positivity
  have eqab : a = b := by
    by_contra hne
    have : (1:ℝ) ≤ |(a:ℝ) - b| := by
      have h : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast h
    rw [if_pos this] at hlt; linarith
  have r3 : (0:ℝ) ≤ (if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) := by split_ifs <;> norm_num
  subst eqab
  refine ⟨v, E, a, v1, hE, hab, (hχ i).2.2, ?_, ?_, ?_⟩
  · have h2 : (y-x)^2 < 10*V := by
      have : (10*V)⁻¹ * (y-x)^2 < 1 := by linarith
      rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at this
    have ey : (a:ℝ) - Nn L = y := by rw [hy]; ring
    rw [ey]; refine (abs_le_of_sq_le_sq (h2.le.trans (by have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 10*V by linarith) (show (0:ℝ) ≤ 10*V by linarith); rw [pow_two]; linarith)) (by linarith) : |y - x| ≤ 10 * V).trans (by linarith)
  · have h2 : al * (E - g) < 1 := by linarith
    have : E - g ≤ 10 * C3' * Nn L / β := by
      rw [le_div_iff₀ βp]; rw [hal, div_mul_eq_mul_div, div_lt_one (by positivity)] at h2; linarith
    refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) βp.le)
  · exact low_P ((inst hD).le _ (inst hD).b) v1 (by linarith)
end M

/-! ## The mean charge is Lipschitz -/
section G
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
/-- mean and variance of `q` for positive weights `w e^{βμq}` -/
lemma mean_der (w q : n → ℝ) (hw : ∀ s, 0 < w s) (β μ : ℝ) :
    HasDerivAt (fun μ => (∑ s, w s * Real.exp (β * μ * q s) * q s) / ∑ s, w s * Real.exp (β * μ * q s))
      (β * ((∑ s, w s * Real.exp (β * μ * q s) * (q s * q s)) / (∑ s, w s * Real.exp (β * μ * q s)) - ((∑ s, w s * Real.exp (β * μ * q s) * q s) / ∑ s, w s * Real.exp (β * μ * q s))^2)) μ := by
  have e : ∀ s, HasDerivAt (fun μ : ℝ => w s * Real.exp (β * μ * q s)) (w s * Real.exp (β * μ * q s) * (β * q s)) μ := fun s => by
    have a : HasDerivAt (fun μ : ℝ => β * μ * q s) (β * q s) μ := by simpa using ((hasDerivAt_id μ).const_mul β).mul_const (q s)
    have := (a.exp).const_mul (w s); rwa [← mul_assoc] at this
  have Z0 : 0 < ∑ s, w s * Real.exp (β * μ * q s) := Finset.sum_pos (fun s _ => mul_pos (hw s) (Real.exp_pos _)) Finset.univ_nonempty
  have d1 : HasDerivAt (fun μ : ℝ => ∑ s, w s * Real.exp (β * μ * q s)) (β * ∑ s, w s * Real.exp (β * μ * q s) * q s) μ := by
    have := HasDerivAt.sum (u := Finset.univ) fun s _ => e s
    convert this using 1
    · funext x; simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have d2 : HasDerivAt (fun μ : ℝ => ∑ s, w s * Real.exp (β * μ * q s) * q s) (β * ∑ s, w s * Real.exp (β * μ * q s) * (q s * q s)) μ := by
    have := HasDerivAt.sum (u := Finset.univ) fun s _ => (e s).mul_const (q s)
    convert this using 1
    · funext x; simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  convert d2.div d1 Z0.ne' using 1
  field_simp
end G

section H22
variable {D : Local} (hD : D.Good)
include hD
lemma Hh_herm (L : ℕ) [NeZero L] (ε : ℝ) : Herm (Hhat D L ε) := by have := Hmu_herm D L ε 0; unfold Hmu at this; simpa using this
/-- `⟨Q⟩_μ` -/
def Qmn (D : Local) (L : ℕ) [NeZero L] (β ε μ : ℝ) : ℝ := (gib β (Hmu D L ε μ) (Qop L)).re
/-- `d⟨Q⟩/dμ = β Var Q` -/
lemma Qmn_der (L : ℕ) [NeZero L] (β ε μ : ℝ) : HasDerivAt (Qmn D L β ε) (β * VarQ D L β ε μ) μ := by
  have hH := Hh_herm hD L ε
  have hc := ((conserve hD) L ‹_› ε).1
  have e1 : Qmn D L β ε = fun μ => (∑ s, dw β (Hhat D L ε) s * Real.exp (β * μ * qtot L s) * qtot L s) / ∑ s, dw β (Hhat D L ε) s * Real.exp (β * μ * qtot L s) := by
    funext μ; exact charge_gib hH (qtot L) hc β μ (qtot L)
  have e2 : (gib β (Hmu D L ε μ) (Qop L * Qop L)).re = (∑ s, dw β (Hhat D L ε) s * Real.exp (β * μ * qtot L s) * (qtot L s * qtot L s)) / ∑ s, dw β (Hhat D L ε) s * Real.exp (β * μ * qtot L s) := by
    have : Qop L * Qop L = diagonal fun s => ((qtot L s * qtot L s : ℝ) : ℂ) := by unfold Qop; rw [diagonal_mul_diagonal]; congr 1; funext s; push_cast; rfl
    rw [this]; exact charge_gib hH (qtot L) hc β μ fun s => qtot L s * qtot L s
  have := mean_der (dw β (Hhat D L ε)) (qtot L) (fun s => (gexp_diag hH β s).2) β μ
  rw [← e2, ← e1] at this
  have e3 := congrFun e1 μ
  simp only [] at e3; rw [← e3] at this
  exact this
/-- tangent inequality for `Π` -/
lemma PiF_tan (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) (ε μ v : ℝ) : v * Qmn D L β ε μ ≤ PiF D ε β L (μ + v) - PiF D ε β L μ := by
  have t := tangent (Hh_herm hD L ε) (qtot L) ((conserve hD) L ‹_› ε).1 β μ v
  have := mul_le_mul_of_nonneg_left t (inv_pos.mpr hβ).le
  unfold PiF; rw [← mul_sub]; refine le_trans (le_of_eq ?_) this
  unfold Qmn Hmu Qop; field_simp
/-- upper half of (H48) -/
lemma H22_up {L : ℕ} [NeZero L] {β ε μ v V : ℝ} (hβ : 0 < β) (hV : ∀ t, 0 ≤ t → t ≤ 1 → VarQ D L β ε (μ + t * v) ≤ V) :
    PiF D ε β L (μ + v) - PiF D ε β L μ - Qmn D L β ε μ * v ≤ β * V * v^2 := by
  have t := PiF_tan hD L hβ ε (μ + v) (-v)
  rw [add_neg_cancel_right] at t
  -- mean value theorem for `t ↦ ⟨Q⟩_{μ+tv} v`
  have dd : ∀ t, HasDerivAt (fun t : ℝ => Qmn D L β ε (μ + t * v) * v) (β * VarQ D L β ε (μ + t * v) * v * v) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => μ + t * v) v t := by simpa using ((hasDerivAt_id t).mul_const v).const_add μ
    exact ((Qmn_der hD L β ε (μ + t * v)).comp t a).mul_const v
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => Qmn D L β ε (μ + t * v) * v) _ one_pos (fun t _ => (dd t).continuousAt.continuousWithinAt) (fun t _ => dd t)
  have k := hV c hc.1.le hc.2.le
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at e
  have k2 : β * VarQ D L β ε (μ + c * v) * v * v ≤ β * V * v^2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k hβ.le) (sq_nonneg v)
    calc _ = β * VarQ D L β ε (μ + c * v) * v^2 := by ring
      _ ≤ _ := this
  linarith
lemma Gcost_nn (L : ℕ) [NeZero L] (β ε μ : ℝ) : 0 ≤ Gcost D L β ε μ := by
  have hH := Hmu_herm D L ε μ
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact le_rfl
  · refine div_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have := dG_eq hH β (npt D L β ε μ p); unfold dG at this; rw [this]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => mul_nonneg (gw_pos hH β i).le (sq_nonneg _)

/-- `Var Q = O(1)`, in the range `0 ≤ VarQ` not needed -/
lemma VarQ_le {L : ℕ} [NeZero L] {β ε μ V : ℝ} (h : VarQ D L β ε μ + Gcost D L β ε μ ≤ V) : VarQ D L β ε μ ≤ V := by linarith [Gcost_nn hD L β ε μ]

/-- lower half of (H48), from a vector with (H46) at `μ` and the sectors of Lemma H.18 (only values `r` at most `cm N`) -/
lemma H22_low {L : ℕ} [NeZero L] {β ε μ v C19 C18 cm : ℝ} (c19 : 0 ≤ C19) (c18 : 0 ≤ C18) (cmp : 0 < cm) (hN1 : 1 ≤ Nn L) (hNc : 1 ≤ cm * Nn L) (hβ : Nn L ≤ β)
    {ψ : Vec (Fock L)} {E : ℝ} {a : ℤ} (h46 : HI.H46 D C19 ε μ β L ψ E a)
    (h18 : E - gs (Hmu D L ε μ) ≤ C19 → ∃ ζ : ℤ → Vec (Fock L), ∀ r : ℤ, |(r:ℝ)| ≤ cm * Nn L → ‖ζ r‖ = 1 ∧ Cnts (ζ r) (a + r) (a + r) ∧
        (ev (ζ r) (Hmu D L ε μ)).re - gs (Hmu D L ε μ) ≤ 2 * (E - gs (Hmu D L ε μ)) + C18 * (1 + (r:ℝ)^2) / Nn L)
    (v1 : |v| ≤ 1) (v2 : |v| ≤ cm * (2 * (C18 + 1))) :
    1 / (8 * (C18 + 1)) * v^2 * Nn L - (3 * C19 + 2 * C18 + 9) ≤ PiF D ε β L (μ + v) - PiF D ε β L μ - Qmn D L β ε μ * v := by
  obtain ⟨-, -, -, -, hQa, hE, -⟩ := h46
  change |((a:ℝ) - Nn L) - Qmn D L β ε μ| ≤ C19 at hQa
  have hN : 0 < Nn L := by linarith
  have βp : 0 < β := hN.trans_le hβ
  have hE1 : E - gs (Hmu D L ε μ) ≤ C19 := hE.trans (by rw [div_le_iff₀ βp]; exact mul_le_mul_of_nonneg_left hβ c19)
  obtain ⟨ζ, hζ⟩ := h18 hE1
  set k := C18 + 1 with hk
  have k1 : 1 ≤ k := by linarith
  set c1 := 1 / (4 * k) with hc1
  have c1p : 0 < c1 := by positivity
  set y := c1 * Nn L * v with hy
  set r : ℤ := round y with hr
  have r1 : |y - r| ≤ 1/2 := abs_sub_round y
  have y1 : |y| ≤ cm * Nn L / 2 := by
    rw [hy, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ c1 * Nn L * (cm * (2 * k)) := mul_le_mul_of_nonneg_left v2 (by positivity)
      _ = _ := by rw [hc1]; field_simp; ring
  have hrm : |(r:ℝ)| ≤ cm * Nn L := by
    have : |(r:ℝ)| ≤ |y| + |y - r| := by have := abs_sub y (y - r); rwa [sub_sub_cancel] at this
    linarith
  obtain ⟨z1, z2, z3⟩ := hζ r hrm
  have hq : (ev (ζ r) (Qop L)).re = (a:ℝ) - Nn L + r := by
    have := (diag_ev z1 (f := fun s => (qtot L s : ℂ)) (z := (((a:ℝ) - Nn L + r : ℝ) : ℂ)) fun s hs => by
      obtain ⟨x1, x2⟩ := z2 s hs
      have x1' : (cnt nup s : ℝ) = a + r := by exact_mod_cast x1
      have x2' : (cnt ndn s : ℝ) = a + r := by exact_mod_cast x2
      show ((((cnt nup s : ℝ) + cnt ndn s) / 2 - Nn L : ℝ) : ℂ) = _
      rw [x1', x2']; congr 1; ring).2
    unfold Qop; rw [this, Complex.ofReal_re]
  have p1 : -(ev (ζ r) (Hmu D L ε (μ + v))).re ≤ PiF D ε β L (μ + v) := by
    have := lower_of_pf (Hmu_herm D L ε (μ + v)) βp (ζ r)
    rw [z1, one_pow, mul_one] at this; unfold PiF; linarith
  have p2 : (ev (ζ r) (Hmu D L ε (μ + v))).re = (ev (ζ r) (Hmu D L ε μ)).re - v * ((a:ℝ) - Nn L + r) := by
    have e : Hmu D L ε (μ + v) = Hmu D L ε μ + ((-v : ℝ) : ℂ) • Qop L := by unfold Hmu; push_cast; rw [add_smul, neg_smul]; abel
    rw [e, ev_add, ev_smul, Complex.add_re, Complex.re_ofReal_mul, hq]; ring
  have p3 := (PiF_bounds D L ε μ βp).2
  have p4 : 8 * Nn L / β ≤ 8 := by rw [div_le_iff₀ βp]; linarith
  have p5 : -C19 ≤ v * (((a:ℝ) - Nn L) - Qmn D L β ε μ) := by
    have : |v * (((a:ℝ) - Nn L) - Qmn D L β ε μ)| ≤ 1 * C19 := by rw [abs_mul]; exact mul_le_mul v1 hQa (abs_nonneg _) zero_le_one
    linarith [(abs_le.mp this).1]
  have p6 : c1 * v^2 * Nn L - 1 ≤ v * r := by
    have : |v * (y - r)| ≤ 1 * (1/2) := by rw [abs_mul]; exact mul_le_mul v1 r1 (abs_nonneg _) zero_le_one
    have h := (abs_le.mp this).2
    have : v * y = c1 * v^2 * Nn L := by rw [hy]; ring
    rw [mul_sub] at h; linarith
  have p7 : C18 * (1 + (r:ℝ)^2) / Nn L ≤ 2 * C18 + c1 / 2 * v^2 * Nn L := by
    have r2 : (r:ℝ)^2 ≤ 2 * y^2 + 1 := by
      have h := sq_abs (y - r); have h2 : |y - r|^2 ≤ (1/2)^2 := pow_le_pow_left₀ (abs_nonneg _) r1 2
      have h3 : (r:ℝ)^2 ≤ 2 * y^2 + 2 * (y - r)^2 := by have := sq_nonneg (2 * y - r); nlinarith
      rw [h] at h2; linarith
    have e1 : C18 * (2 * y^2) ≤ c1 / 2 * v^2 * Nn L * Nn L := by
      have : C18 * (2 * y^2) ≤ k * (2 * y^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine this.trans (le_of_eq ?_); rw [hy, hc1]; field_simp; ring
    rw [div_le_iff₀ hN]
    have e2 : 2 * C18 ≤ 2 * C18 * Nn L := by have := mul_le_mul_of_nonneg_left hN1 (show 0 ≤ 2 * C18 by linarith); linarith
    have e3 := mul_le_mul_of_nonneg_left r2 c18
    linarith
  have p8 : 1 / (8 * k) = c1 / 2 := by rw [hc1]; field_simp; norm_num
  rw [p8]; rw [p2] at p1; linarith

/-- **(H48) at one point.**  The constants depend on the numbers of Theorem H.16 and on the letters only; the hypotheses are the three bounds used by Lemma H.19 at `μ`,
and `Var Q ≤ CT3` on the segment. -/
theorem H_22_pt (CT3 : ℝ) : ∃ (cq C v0 e : ℝ) (L0 : ℕ), 0 < cq ∧ 0 < C ∧ 0 < v0 ∧ 0 < e ∧ e ≤ 1 ∧ 4 ≤ L0 ∧ ∀ ε, 0 < ε → ε ≤ e → ∀ (L : ℕ) (_ : NeZero L), Even L → L0 ≤ L →
    ∀ β, Nn L ≤ β → β ≤ 2 * Nn L → ∀ μ, |μ| ≤ 1 →
    PrS β (Hmu D L ε μ) 1 ≤ 2 * (1 + 1) * Real.exp (-(β * uStar D ε * (1:ℕ))) →
    (gib β (Hmu D L ε μ) (HI.fcal (Pop D.bF) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0)).re ≤ ((Nn L)^4)⁻¹ →
    ∀ v, |v| ≤ v0 → (∀ t, 0 ≤ t → t ≤ 1 → VarQ D L β ε (μ + t * v) + Gcost D L β ε (μ + t * v) ≤ CT3) →
      let R := PiF D ε β L (μ + v) / Nn L - PiF D ε β L μ / Nn L - (gib β (Hmu D L ε μ) (Qop L)).re / Nn L * v
      cq * v^2 - C / Nn L ≤ R ∧ R ≤ C * v^2 := by
  obtain ⟨C19, e3, L19, c19, e3p, e31, L194, h19⟩ := H_19_pt hD CT3
  obtain ⟨e18, e18p, h18⟩ := H_18_proof hD
  obtain ⟨C18, cm, c18, cmp, h18⟩ := h18 (mOrd / 8) (by unfold mOrd; norm_num) C19
  refine ⟨1 / (8 * (C18 + 1)), 3 * C19 + 2 * C18 + 9 + 2 * |CT3|, min 1 (cm * (2 * (C18 + 1))), min e3 e18, L19 + ⌈1/cm⌉₊, by positivity, by positivity, by positivity, by positivity,
    (min_le_left _ _).trans e31, by omega, ?_⟩
  intro ε h0 hl L nz hev hL β b1 b2 μ hμ f14 f15 v hv f16
  have hN := Nn_pos (L := L)
  have hN1 := N1 (L := L) (by omega)
  have βp : 0 < β := hN.trans_le b1
  have hNc : 1 ≤ cm * Nn L := by
    have q := Nat.le_ceil (1/cm)
    have q2 : ((⌈1/cm⌉₊:ℕ):ℝ) ≤ L := by exact_mod_cast (by omega)
    have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have q3 : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
    have := (q.trans q2).trans q3
    rw [div_le_iff₀ cmp] at this; linarith
  have f0 := f16 0 le_rfl zero_le_one
  rw [zero_mul, add_zero] at f0
  obtain ⟨ψ, E, a, h46⟩ := h19 ε h0 (hl.trans (min_le_left _ _)) L nz hev (by omega) β b1 μ hμ f14 f15 f0
  have low := H22_low hD c19 c18 cmp hN1 hNc b1 h46 (fun hE => by
    obtain ⟨ζ, hζ⟩ := h18 ε h0 (hl.trans (min_le_right _ _)) L nz hev (by omega) μ hμ ψ E a a h46.1 h46.2.1 h46.2.2.1 hE h46.2.2.2.2.2.2
    exact ⟨ζ, fun r hr => ⟨(hζ r hr).1, (hζ r hr).2.1, (hζ r hr).2.2.2.1⟩⟩) (hv.trans (min_le_left _ _)) (hv.trans (min_le_right _ _))
  have up := H22_up hD (V := |CT3|) βp (μ := μ) (ε := ε) (v := v) (L := L) fun t t0 t1 => (VarQ_le hD (f16 t t0 t1)).trans (le_abs_self _)
  intro R
  have eR : R * Nn L = PiF D ε β L (μ + v) - PiF D ε β L μ - Qmn D L β ε μ * v := by simp only [R]; unfold Qmn; field_simp
  rw [← eR] at low up
  have a0 := abs_nonneg CT3
  constructor
  · have : (1 / (8 * (C18 + 1)) * v^2 - (3 * C19 + 2 * C18 + 9 + 2 * |CT3|) / Nn L) * Nn L ≤ R * Nn L := by
      rw [sub_mul, div_mul_cancel₀ _ hN.ne']; linarith
    exact le_of_mul_le_mul_right this hN
  · have : R * Nn L ≤ ((3 * C19 + 2 * C18 + 9 + 2 * |CT3|) * v^2) * Nn L := by
      have t1 : β * |CT3| * v^2 ≤ 2 * Nn L * |CT3| * v^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b2 a0) (sq_nonneg v)
      have t2 : 0 ≤ (3 * C19 + 2 * C18 + 9) * (v^2 * Nn L) := by positivity
      nlinarith
    exact le_of_mul_le_mul_right this hN

/-- **Corollary H.22(b)** from Theorems H.1, H.14, H.16 and Proposition H.15 (Lemma H.18 is proved in FH.HX_H18).  `cq, C, v0` depend on `CT3` and the letters only. -/
theorem H_22b_of (CT3 : ℝ) : ∃ cq C v0 : ℝ, 0 < cq ∧ 0 < C ∧ 0 < v0 ∧ ∀ {CT1 K μs e1 e14 e15 e16 c Cβ : ℝ} {L1 L15 L16 : ℕ}, μs ≤ 1 → 0 < e1 → 0 < e14 → 0 < e15 → 0 < e16 →
    H_1 D CT1 μs e1 c Cβ L1 → H_14 D μs e14 → H_15 D CT1 K μs e15 L15 → H_16 D CT3 μs e16 c Cβ L16 →
    ∃ (ε1 : ℝ) (L0 : ℕ), 0 < ε1 ∧ H_22b D cq C v0 μs ε1 L0 := by
  obtain ⟨cq, C, v0, e, L0, p1, p2, p3, p4, -, L04, h⟩ := H_22_pt hD CT3
  refine ⟨cq, C, v0, p1, p2, p3, ?_⟩
  intro CT1 K μs e1 e14 e15 e16 c Cβ L1 L15 L16 hμ1 q1 q14 q15 q16 h1 h14 h15 h16
  obtain ⟨L14, h14⟩ := h14 1 one_pos
  refine ⟨min (min (min e1 e14) (min e15 e16)) e, L0 + L1 + L14 + L15 + L16, by positivity, ?_⟩
  intro ε h0 hl L nz hev hL β hA hB μ v hμ hμv hv
  simp only [lt_min_iff] at hl
  obtain ⟨⟨⟨l1, l14⟩, ⟨l15, l16⟩⟩, l0⟩ := hl
  have hN1 := N1 (L := L) (by omega)
  have b2 : β ≤ (Nn L)^4 := by
    refine hB.2.trans ?_
    have L2 : (2:ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
    have n2 : (2:ℝ) ≤ Nn L := by unfold Nn; nlinarith
    have n3 : Nn L ≤ (Nn L)^3 := le_self_pow₀ hN1 (by norm_num)
    calc 2 * Nn L ≤ Nn L^3 * Nn L := mul_le_mul_of_nonneg_right (n2.trans n3) (by linarith)
      _ = _ := by ring
  refine h ε h0 l0.le L nz hev (by omega) β hB.1 hB.2 μ (hμ.trans hμ1) (h14 ε h0 l14 L nz hev (by omega) β hA hB.1 b2 μ hμ 1 le_rfl)
    (h15 ε h0 l15.le L nz hev (by omega) β hA hB.1 b2 μ hμ fun j => h1 ε h0 l1 L nz hev (by omega) β hA (Or.inl hB) μ hμ j _ (Or.inl rfl)).1 v hv fun t t0 t1 => ?_
  refine h16 ε h0 l16 L nz hev (by omega) β hA (Or.inl hB) _ ?_
  have e : μ + t * v = (1 - t) * μ + t * (μ + v) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  have a1 := mul_le_mul_of_nonneg_left hμ (by linarith : 0 ≤ 1 - t); have a2 := mul_le_mul_of_nonneg_left hμv t0
  linarith
end H22
end FH.HX
#print axioms FH.HX.H_19_pt
#print axioms FH.HX.H_22_pt
#print axioms FH.HX.H_22b_of
