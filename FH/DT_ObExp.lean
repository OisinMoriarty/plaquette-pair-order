/-
Transferring an exponential test at zero field to an expectation under the target field, with exactly the kernel of D.9.
-/
import FH.DT_Frozen
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K
namespace Squares
open Classical
variable {P : Params} {m j n : ℕ} {r t x : ℝ} {hm : 0 < m}
  {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}
  {A' C C' C₃ : ℝ}

theorem doubled (P : Params) (Ψ : ℕ → History → ℝ) (u : Word) (b : V3_D) (m : ℕ)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (x : ℝ) :
    wT P Ψ m b u ev ts * er (Real.exp x) ≤
    wT P Ψ m ((2:ℝ) • b) u ev ts + wT P Ψ m 0 u ev ts * er (Real.exp (2*x)) := by
  let d := curT P m (tH u ts ev)
  rcases le_total x (dot3_D b d) with k|k
  · refine le_add_right ?_
    have hx : dot3_D ((2:ℝ) • b) d = 2*dot3_D b d := by
      simp only [dot3_D,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    have v : dot3_D b d ≤ dot3_D ((2:ℝ) • b) d + -x := by linarith
    refine (mul_le_mul_right' (shift_wT (Φ:=Ψ) (w:=u) (ev:=ev) (ts:=ts) v) _).trans (le_of_eq ?_)
    rw [mul_right_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  · refine le_add_left ?_
    have v : dot3_D b d ≤ dot3_D 0 d + x := by simpa [dot3_D] using k
    refine (mul_le_mul_right' (shift_wT (Φ:=Ψ) (w:=u) (ev:=ev) (ts:=ts) v) _).trans (le_of_eq ?_)
    rw [mul_comm (er _),mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,two_mul]

theorem double_Z (ms : MeasT Φ m) (P : Params) (w : V3_D) (X : THist → ℝ) :
    ZperF P Φ m w (fun h => er (Real.exp (X h))) ≤
    Zper P Φ m ((2:ℝ) • w) + ZperF P Φ m 0 (fun h => er (Real.exp (2*X h))) := by
  simp only [← ZperF_one,zperF_eq,mul_one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_add_left (wT_meas ms _ _ ev)]
  exact lintegral_mono fun ts => doubled _ _ _ _ _ _ _ _

def reserve (P : Params) (d : ℝ) (j : ℕ) := (2:ℝ)^j*(d^2*(rj d j)^P.σ)

def Law0 (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (o : Site) (C : ℝ) (j : ℕ) (T : Test) : Prop :=
  ∃ X : THist → ℝ,
    (∀ h, RegT m (0,0) h → place m o T h ≤ er (C*(rj m j/m)*X h)) ∧
    ZperF P Φ m 0 (fun h => er (Real.exp (2*X h))) ≤
      er (Real.exp (P.p*(m:ℝ)^3 + C*reserve P m j))

def price (C U : ℝ) := C*(|U|+C+4)

theorem support {U : ℝ} (a : Rows.Shape P m) (ms : MeasT Φ m)
    (v : 4*|C₃| * V3_D.sq w * (m:ℝ)^3 + (m:ℝ)^(2+P.σ) ≤ A')
    (low : lower (P.p * (m:ℝ)^3 - A') (Zper P Φ m w))
    (hu : upper (Zper P Φ m ((2:ℝ) • w))
      (P.p * (m:ℝ)^3 + C₃ * V3_D.sq ((2:ℝ) • w) * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ)))
    (hC : 0 < C) {X : THist → ℝ}
    (hz : ZperF P Φ m 0 (fun h => er (Real.exp (2*X h))) ≤
      er (Real.exp (P.p*(m:ℝ)^3 + C*reserve P m j))) :
    ZperF P Φ m w (fun h => er (X h)) ≤
      er ((|U|+C+4)*(A'+reserve P m j))*Zper P Φ m w := by
  have d0 := a.pos
  have f := a.σ
  have r := Rows.r_pos a j
  have u : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s : (m:ℝ)^(2+P.σ) ≤ A' := le_trans (le_add_of_nonneg_left (by positivity)) v
  have o : 1 ≤ (m:ℝ)^(2+P.σ) := Real.one_le_rpow a.one (by positivity)
  have o' := o.trans s
  have hA : 0 ≤ A' := by linarith
  have hR : 0 ≤ reserve P m j := by unfold reserve; positivity
  let L := (|U|+C+3)*(A'+reserve P m j)
  have hl : 0 ≤ L := by unfold L; positivity
  have x := mul_nonneg (abs_nonneg U) hA
  have x' := mul_nonneg (abs_nonneg U) hR
  have p := mul_nonneg hC.le hA
  have p' := mul_nonneg hC.le hR
  have h1 : ZperF P Φ m w (fun h => er (Real.exp (X h))) ≤
      er (Real.exp (P.p*(m:ℝ)^3-A'+L)) := by
    refine (double_Z ms P w X).trans (Charge.exp_pair (up_iff.1 hu) hz ?_ ?_)
    · rw [sq_smul]
      have z := mul_le_mul (le_abs_self U) s (by positivity) (abs_nonneg _)
      have q := mul_le_mul_of_nonneg_right (le_abs_self C₃)
        (show 0 ≤ V3_D.sq w * (m:ℝ)^3 by positivity)
      unfold L
      linarith
    · unfold L
      linarith
  refine (zf_exp ms (low_iff.1 low) h1 le_rfl).trans ?_
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add hl zero_le_one]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by unfold L; linarith)) _

theorem transfer {U : ℝ} (a : Rows.Shape P m) (hd : b₀ ∣ m) (hm : 0 < m)
    (ms : MeasT Φ m) (v : 4*|C₃| * V3_D.sq w * (m:ℝ)^3 + (m:ℝ)^(2+P.σ) ≤ A')
    (low : lower (P.p * (m:ℝ)^3 - A') (Zper P Φ m w))
    (hu : upper (Zper P Φ m ((2:ℝ) • w))
      (P.p * (m:ℝ)^3 + C₃ * V3_D.sq ((2:ℝ) • w) * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ)))
    (hC : 0 < C) {T : Test} (hT : JM T) (h0 : Law0 P Φ m o C j T) :
    mix P Φ m w o T ≤ er (price C U * Rows.share P m A' j)*Zper P Φ m w := by
  obtain ⟨X,k,hX⟩ := h0
  have r := Rows.r_pos a j
  have d0 := a.pos
  rw [mix_swap hd hm ms hT]
  refine le_trans (zf_reg hd hm k) ?_
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ C*(rj m j/m) by positivity)]
  rw [zf_smul _ ENNReal.ofReal_ne_top]
  refine er_smul (by positivity) (support a ms v low hu hC hX) (le_of_eq ?_)
  unfold price reserve Rows.share rj
  field_simp
end Squares
end FH.DT
#print axioms FH.DT.Squares.transfer

