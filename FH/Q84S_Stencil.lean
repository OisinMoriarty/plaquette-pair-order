/- Local estimates for arbitrary-order differences on a finite forward stencil.
The domain need not be ordered or infinite. In particular, the points may
repeat when the period of a grid is smaller than the order. -/
import FH.Q84K_Bands

open scoped ComplexConjugate
noncomputable section
namespace FH.Q84.S
variable {G : Type*} [AddMonoid G] {x v : G} {n : ℕ} {h A B : ℝ} {f g : G → ℂ}

lemma fd_succ (v : G) (n : ℕ) (f : G → ℂ) (x : G) :
    fd v (n+1) f x = fd v n f (x + v) - fd v n f x := by rfl

def diff (v : G) (f : G → ℂ) (x : G) : ℂ := f (x + v) - f x

lemma fd_diff (v : G) (n : ℕ) (f : G → ℂ) (x : G) :
    fd v n (diff v f) x = fd v (n+1) f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [fd_succ, ih, ih]
    rfl

lemma fd_shift (v : G) (n : ℕ) (f : G → ℂ) (x : G) :
    fd v n (fun y => f (y + v)) x = fd v n f (x + v) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [fd_succ, ih, ih]
    rfl

lemma fd_add (v : G) (n : ℕ) (f g : G → ℂ) (x : G) :
    fd v n (fun y => f y + g y) x = fd v n f x + fd v n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fd_succ, ih, ih, fd_succ, fd_succ]; ring

lemma fd_sub (v : G) (n : ℕ) (f g : G → ℂ) (x : G) :
    fd v n (fun y => f y - g y) x = fd v n f x - fd v n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fd_succ, ih, ih, fd_succ, fd_succ]; ring

lemma fd_const_mul (v : G) (n : ℕ) (z : ℂ) (f : G → ℂ) (x : G) :
    fd v n (fun y => z * f y) x = z * fd v n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fd_succ, ih, ih, fd_succ, mul_sub]

lemma fd_const_succ (v : G) (n : ℕ) (z : ℂ) (x : G) :
    fd v (n+1) (fun _ => z) x = 0 := by
  induction n generalizing x with
  | zero => simp [fd]
  | succ n ih => rw [fd_succ, ih, ih, sub_self]

lemma fd_conj (v : G) (n : ℕ) (f : G → ℂ) (x : G) :
    fd v n (fun y => conj (f y)) x = conj (fd v n f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fd_succ, ih, ih, fd_succ, map_sub]

lemma fd_congr (hfg : ∀ i : ℕ, i ≤ n → f (x + i • v) = g (x + i • v)) :
    fd v n f x = fd v n g x := by
  induction n generalizing x with
  | zero => simpa only [zero_smul, add_zero] using hfg 0 le_rfl
  | succ n ih =>
    rw [fd_succ, fd_succ]
    refine congrArg₂ (· - ·) (ih fun i hi => ?_) (ih fun i hi => hfg i (by omega))
    rw [add_assoc, ← succ_nsmul']
    exact hfg (i+1) (by omega)

/-- A uniform bound on every sub-stencil. The factor h is the scaled step. -/
def Jet (v : G) (n : ℕ) (x : G) (h A : ℝ) (f : G → ℂ) : Prop :=
  ∀ i k : ℕ, i + k ≤ n → ‖fd v k f (x + i • v)‖ ≤ A * h^k

lemma Jet.bound (hf : Jet v n x h A f) : ‖fd v n f x‖ ≤ A * h^n := by
  simpa only [zero_smul, add_zero] using hf 0 n (by omega)

lemma Jet.value (hf : Jet v n x h A f) (i : ℕ) (hi : i ≤ n) :
    ‖f (x + i • v)‖ ≤ A := by
  simpa only [fd, pow_zero, mul_one] using hf i 0 hi

lemma Jet.succ (h0 : ∀ i : ℕ, i ≤ n+1 → ‖f (x + i • v)‖ ≤ A)
    (h1 : Jet v n x h (A*h) (diff v f)) : Jet v (n+1) x h A f := by
  intro i k hik
  cases k with
  | zero => simpa only [fd, pow_zero, mul_one] using h0 i hik
  | succ k =>
    have H := h1 i k (by omega)
    rw [fd_diff, mul_assoc, ← pow_succ'] at H
    exact H

lemma Jet.mono (hf : Jet v n x h A f) (hh : 0 ≤ h) (hAB : A ≤ B) :
    Jet v n x h B f :=
  fun i k hik => (hf i k hik).trans (mul_le_mul_of_nonneg_right hAB (pow_nonneg hh k))

lemma Jet.congr (hf : Jet v n x h A f) (he : ∀ i : ℕ, i ≤ n → f (x + i • v) = g (x + i • v)) :
    Jet v n x h A g := by
  intro i k hik
  have eq : fd v k f (x + i • v) = fd v k g (x + i • v) := by
    apply fd_congr
    intro j hj
    rw [add_assoc, ← add_nsmul]
    exact he (i+j) (by omega)
  rw [← eq]
  exact hf i k hik

lemma Jet.left (hf : Jet v (n+1) x h A f) : Jet v n x h A f :=
  fun i k hik => hf i k (by omega)

lemma Jet.right (hf : Jet v (n+1) x h A f) : Jet v n x h A (fun y => f (y + v)) := by
  intro i k hik
  rw [fd_shift, add_assoc, ← succ_nsmul]
  exact hf (i+1) k (by omega)

lemma Jet.step (hf : Jet v (n+1) x h A f) : Jet v n x h (A*h) (diff v f) := by
  intro i k hik
  rw [fd_diff, mul_assoc, ← pow_succ']
  exact hf i (k+1) (by omega)

lemma Jet.add (hf : Jet v n x h A f) (hg : Jet v n x h B g) :
    Jet v n x h (A+B) (fun y => f y + g y) := by
  intro i k hik
  rw [fd_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf i k hik) (hg i k hik))

lemma Jet.sub (hf : Jet v n x h A f) (hg : Jet v n x h B g) :
    Jet v n x h (A+B) (fun y => f y - g y) := by
  intro i k hik
  rw [fd_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf i k hik) (hg i k hik))

lemma Jet.neg (hf : Jet v n x h A f) : Jet v n x h A (fun y => -f y) := by
  intro i k hik
  rw [show (fun y => -f y) = (fun y => (-1 : ℂ) * f y) by funext y; ring,
    fd_const_mul, norm_mul, norm_neg, norm_one, one_mul]
  exact hf i k hik

lemma Jet.conjugate (hf : Jet v n x h A f) : Jet v n x h A (fun y => conj (f y)) := by
  intro i k hik
  rw [fd_conj, RCLike.norm_conj]
  exact hf i k hik

lemma jet_const (hh : 0 ≤ h) (z : ℂ) : Jet v n x h ‖z‖ (fun _ => z) := by
  intro i k _
  cases k with
  | zero => simp [fd]
  | succ k => rw [fd_const_succ, norm_zero]; positivity

lemma Jet.mul (hf : Jet v n x h A f) (hg : Jet v n x h B g)
    (hh : 0 ≤ h) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Jet v n x h (2^n * A * B) (fun y => f y * g y) := by
  induction n generalizing A B f g with
  | zero =>
    intro i k hik
    obtain rfl : k = 0 := by omega
    simp only [fd, pow_zero, one_mul, mul_one, norm_mul]
    exact mul_le_mul (hf.value i hik) (hg.value i hik) (norm_nonneg _) hA
  | succ n ih =>
    refine Jet.succ (fun i hi => ?_) ?_
    · rw [norm_mul]
      have hb := mul_le_mul (hf.value i hi) (hg.value i hi) (norm_nonneg _) hA
      rw [mul_assoc]
      exact hb.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    · have h₁ := ih hf.step hg.left (by positivity) hB
      have h₂ := ih hf.right hg.step hA (by positivity)
      have eq : diff v (fun y => f y * g y) =
          fun y => diff v f y * g y + f (y + v) * diff v g y := by
        funext y; unfold diff; ring
      rw [eq]
      exact (h₁.add h₂).mono hh (le_of_eq (by ring))

/-- A reciprocal bound using only the unscaled size of the function and a
positive lower bound on its norm. The constant does not see the group, point
or step size. -/
def invCost (A B : ℝ) : ℕ → ℝ
  | 0 => B⁻¹
  | n+1 => B⁻¹ + 2^n * A * (2^n * invCost A B n * invCost A B n)

lemma invCost_nonneg (hA : 0 ≤ A) (hB : 0 < B) (n : ℕ) :
    0 ≤ invCost A B n := by
  induction n with
  | zero => rw [invCost]; positivity
  | succ n ih => rw [invCost]; positivity

lemma Jet.inv (hf : Jet v n x h A f) (hh : 0 ≤ h) (hA : 0 ≤ A) (hB : 0 < B)
    (hb : ∀ i : ℕ, i ≤ n → B ≤ ‖f (x + i • v)‖) :
    Jet v n x h (invCost A B n) (fun y => (f y)⁻¹) := by
  induction n generalizing f with
  | zero =>
    intro i k hik
    obtain rfl : k = 0 := by omega
    simp only [fd, pow_zero, mul_one, invCost, norm_inv]
    exact inv_anti₀ hB (hb i hik)
  | succ n ih =>
    have hn := invCost_nonneg hA hB n
    rw [invCost]
    refine Jet.succ (fun i hi => ?_) ?_
    · rw [norm_inv]
      exact (inv_anti₀ hB (hb i hi)).trans (le_add_of_nonneg_right (by positivity))
    have hL := ih hf.left (fun i hi => hb i (by omega))
    have hR := ih hf.right (fun i hi => by
      rw [add_assoc, ← succ_nsmul]
      exact hb (i+1) (by omega))
    have hP := hf.step.mul (hL.mul hR hh hn hn) hh (by positivity) (by positivity)
    refine (hP.neg.mono hh ?_).congr ?_
    · rw [add_mul]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
      ring
    · intro i hi
      have hne : f (x + i • v) ≠ 0 := norm_pos_iff.mp (hB.trans_le (hb i (by omega)))
      have hn' : f (x + i • v + v) ≠ 0 := by
        rw [add_assoc, ← succ_nsmul]
        exact norm_pos_iff.mp (hB.trans_le (hb (i+1) (by omega)))
      unfold diff
      field_simp
      ring

lemma fd_coarse (h0 : ∀ y : G, ‖f y‖ ≤ A) (v : G) (n : ℕ) (x : G) :
    ‖fd v n f x‖ ≤ 2^n * A := by
  induction n generalizing x with
  | zero => simpa only [fd, pow_zero, one_mul] using h0 x
  | succ n ih =>
    rw [fd_succ]
    exact (norm_sub_le _ _).trans ((add_le_add (ih _) (ih _)).trans (le_of_eq (by ring)))

lemma fd_support (hf : fd v n f x ≠ 0) : ∃ i : ℕ, i ≤ n ∧ f (x + i • v) ≠ 0 := by
  by_contra! hn
  have he : fd v n f x = fd v n (fun _ => 0) x := fd_congr hn
  apply hf
  rw [he]
  cases n with
  | zero => rfl
  | succ n => exact fd_const_succ v n 0 x

end FH.Q84.S
#print axioms FH.Q84.S.Jet.mul
#print axioms FH.Q84.S.Jet.inv
#print axioms FH.Q84.S.fd_support
#print axioms FH.Q84.S.fd_coarse
