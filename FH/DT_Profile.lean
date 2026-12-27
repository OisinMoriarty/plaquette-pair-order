/-
Dual test for the truncated quadratic cost of the signed flux. The two charges of the inequality are additive over an arbitrary decomposition.
-/
import FH.DT_Wide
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


def shift (a : M) (f : M → ℝ) := fun x => f (x+a)
def gauge (f : M → ℝ) (r : ℝ) := ∑ x, hfun (f x/r)
def Pay (f : M → ℝ) (k u : ℝ) : Prop :=
  ∀ y : M → ℝ, (∀ x, |y x| ≤ 1) →
    ∑ x, 2*y x*f x ≤ k*(∑ x, (y x)^2) + u

theorem hf_lo (x : ℝ) : ∃ s, |s| ≤ 1 ∧ hfun x ≤ 2*s*x-s^2 := by
  rcases le_total |x| 1 with h|h
  · exact ⟨x,h,(min_le_left _ _).trans (le_of_eq (by ring))⟩
  rcases le_total 0 x with z|z
  · rw [abs_of_nonneg z] at h
    exact ⟨(1:ℝ),by norm_num,(min_le_right _ _).trans (by rw [abs_of_nonneg z]; linarith)⟩
  · rw [abs_of_nonpos z] at h
    exact ⟨(-1:ℝ),by norm_num,(min_le_right _ _).trans (by rw [abs_of_nonpos z]; linarith)⟩

theorem hf_hi (x : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    2*s*x ≤ s^2 + 2*hfun x := by
  have t : s*x ≤ |x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs)
  unfold hfun
  rcases le_total (x^2) |x| with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (s-x)]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg s]

theorem gauge_nn (f : M → ℝ) (r : ℝ) : 0 ≤ gauge f r :=
  Finset.sum_nonneg fun _ _ => le_min (sq_nonneg _) (abs_nonneg _)

theorem basic (f : M → ℝ) (hr : 0 < r) : Pay f r (2*r*gauge f r) := by
  intro y hy
  rw [gauge,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have e := mul_le_mul_of_nonneg_right (hf_hi (f x/r) (hy x)) hr.le
  rw [add_mul,← mul_div_assoc,div_mul_cancel₀ _ hr.ne'] at e
  linarith

theorem Pay.zero (k u : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) : Pay (0 : M → ℝ) k u := by
  intro y _
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  positivity

theorem Pay.mono (h : Pay f k u) (k' : k ≤ l) (u' : u ≤ v) : Pay f l v := by
  intro y hy
  exact (h y hy).trans (add_le_add (mul_le_mul_of_nonneg_right k' (by positivity)) u')

theorem Pay.add (h : Pay f k u) (h' : Pay g l v) : Pay (f+g) (k+l) (u+v) := by
  intro y hy
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  linarith [h y hy,h' y hy]

theorem Pay.neg (h : Pay f k u) : Pay (-f) k u := by
  intro y hy
  simpa only [Pi.neg_apply,mul_neg,neg_mul,neg_sq] using h (fun x => -y x) (by simpa using hy)

theorem Pay.sub (h : Pay f k u) (h' : Pay g l v) : Pay (f-g) (k+l) (u+v) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem Pay.smul (h : Pay f k u) (ht : 0 ≤ t) : Pay (t • f) (t*k) (t*u) := by
  intro y hy
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h y hy) ht).trans_eq (by ring))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => le_of_eq (by simp [mul_left_comm,mul_assoc])

theorem Pay.sh (h : Pay f k u) (a : M) : Pay (shift a f) k u := by
  intro y hy
  let y' := fun z => y (z-a)
  have hk := h y' (fun z => hy _)
  have h1 := Equiv.sum_comp (Equiv.addRight a) (fun z => 2*y' z*f z)
  have h2 := Equiv.sum_comp (Equiv.addRight a) (fun z => y' z^2)
  rw [← h1,← h2] at hk
  simpa [shift,y'] using hk

theorem Pay.sum {I : Type} {S : Finset I} {F : I → M → ℝ} {K U : I → ℝ}
    (h : ∀ i ∈ S, Pay (F i) (K i) (U i)) :
    Pay (∑ i ∈ S, F i) (∑ i ∈ S, K i) (∑ i ∈ S, U i) := by
  intro y hy
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => h i hi y hy

theorem Pay.bound (h : Pay f k u) (hr : 0 < r) (ht : 1 ≤ t) (hb : k ≤ t*r) :
    r * gauge f r ≤ t*u := by
  choose y e q using fun x : M => hf_lo (f x/r)
  have z : 0 < t := by linarith
  let v := fun x => y x/t
  have ev (x : M) : |v x| ≤ 1 := by
    rw [show v x = y x/t from rfl,abs_div,abs_of_pos z,div_le_iff₀ z,one_mul]
    exact (e x).trans ht
  have b := (h v ev).trans (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) le_rfl)
  rw [← sub_le_iff_le_add'] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b z.le)
  rw [gauge,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  exact (mul_le_mul_of_nonneg_left (q x) hr.le).trans_eq (by unfold v; field_simp)

end Mesh
end FH.DT
#print axioms FH.DT.Mesh.Pay.bound

