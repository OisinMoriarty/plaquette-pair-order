/-
Total over every translate of an endpoint discrepancy in a volume current. A discrete derivative costs only a pair of faces.
-/
import FH.DT_Fields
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

namespace Mesh
open Classical
variable {M : Type} [AddCommGroup M] [Fintype M]
variable {f g : M → ℝ} {a b c : M} {n p q j N : ℕ} {r k l u v t : ℝ}


def variation (f : M → ℝ) := ∑ x, |f x|
theorem vn (f : M → ℝ) : 0 ≤ variation f := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem vt (a : M) (f : M → ℝ) : variation (shift a f) = variation f :=
  Equiv.sum_comp (Equiv.addRight a) (fun x => |f x|)
theorem va (f g : M → ℝ) : variation (f+g) ≤ variation f + variation g := by
  unfold variation
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le _ _
theorem vd (a : M) (f : M → ℝ) : variation (delta a f) ≤ 2*variation f := by
  rw [two_mul]
  exact le_trans (b:=variation f+variation (shift a f)) (by
    unfold variation
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub _ _) (by rw [vt])
theorem vb (a : M) (n : ℕ) (f : M → ℝ) : variation (band a n f) ≤ n * variation f := by
  unfold variation
  simp only [band,Finset.sum_apply]
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun i _ => (vt (i • a) f).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rfl

def patchSum (a b c : M) (n p q : ℕ) (f : M → ℝ) := band a n (band b p (band c q f))
theorem volume (hn : (n:ℝ) ≤ 4*r) (hp : (p:ℝ) ≤ 4*r) (hq : (q:ℝ) ≤ 4*r)
    (a b c : M) (f : M → ℝ) :
    variation (patchSum a b c n p q f) ≤ 64*r^3*variation f := by
  have o : 0 ≤ r := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine (vb _ _ _).trans ?_
  refine le_trans (mul_le_mul hn (vb _ _ _) (vn _) (by positivity)) ?_
  have z := mul_le_mul hp (vb c q f) (vn _) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left z (by positivity)) ?_
  have u := mul_le_mul_of_nonneg_right hq (vn f)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem rim (hp : (p:ℝ) ≤ 4*r) (hq : (q:ℝ) ≤ 4*r)
    (a b c : M) (n : ℕ) (f : M → ℝ) :
    variation (patchSum a b c n p q (delta a f)) ≤ 32*r^2*variation f := by
  have o : 0 ≤ r := by linarith [Nat.cast_nonneg (α:=ℝ) p]
  rw [patchSum,band_delta,band_delta,FTC]
  refine (vd _ _).trans ?_
  have z := mul_le_mul hp (vb c q f) (vn _) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((vb _ _ _).trans z) (by norm_num)).trans ?_
  have u := mul_le_mul_of_nonneg_right hq (vn f)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity)).trans_eq ?_
  ring

theorem drift (hn : (n:ℝ) ≤ 4*r) (hp : (p:ℝ) ≤ 4*r) (hq : (q:ℝ) ≤ 4*r)
    (a b c : M) (f g : M → ℝ) :
    variation (patchSum a b c n p q (delta a f + delta b g)) ≤
      32*r^2*(variation f + variation g) := by
  rw [patchSum,band_add,band_add,band_add,mul_add]
  refine (va _ _).trans (add_le_add (rim hp hq a b c n f) ?_)
  rw [band_comm a n b]
  exact rim hn hq b a c p g

theorem charge_err (x y : ℝ) : hfun x ≤ 2*hfun y + 2*|y-x| := by
  obtain ⟨s,e,u⟩ := hf_lo x
  have v := hf_hi y e
  have g : s * (x-y) ≤ |y-x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm y x]
    exact mul_le_of_le_one_left (abs_nonneg _) e
  linarith

theorem gauge_err (hr : 0 < r) (f g : M → ℝ) :
    gauge f r ≤ 2*gauge (f+g) r + 2*variation g / r := by
  rw [gauge,gauge,variation,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (charge_err _ ((f+g) x/r)).trans_eq ?_
  rw [Pi.add_apply,← sub_div,add_sub_cancel_left,abs_div,abs_of_pos hr,mul_div_assoc]
end Mesh
end FH.DT
#print axioms FH.DT.Mesh.drift
#print axioms FH.DT.Mesh.gauge_err

