import FH.B86A_Book
open FH.C
noncomputable section
namespace FH.B86A
variable {M : PM} {g : ℝ}
variable (U : Pot M) (F : Fam M g) (R : ℝ) (W j D : ℕ) (b e s t : ℝ)
def cost : Particle F W → ℝ
  | .inl a => (liftA s (F.lab a)).A
  | .inr a => R^D * (liftA s (F.lab a.1)).book b

def need (E : ℝ) : (newFam U F R W j b e).ι → ℝ
  | .inl cl => (cl.1.1.factorial : ℝ)⁻¹ * ∏ i, cost F R W D b s (cl.1.2 i)
  | .inr (.inl a) => (liftA s (F.lab a.1)).A
  | .inr (.inr (k,a)) => if k = 0 then (liftA s (F.lab a.1)).A
      else if k = 1 then (liftA s (F.lab a.1)).A * E
      else R^D * (liftA s (F.lab a.1)).book b * E

variable (ha : ∀ a, 0 ≤ (F.lab a).A) (hm : ∀ a, W ≤ (F.lab a).m)
    (hr : 1 ≤ R) (hst : s ≤ t) (hp : R^D ≤ Real.exp ((t-s)*W))
include ha hm hr hst hp
set_option maxHeartbeats 1000000 in
theorem step (ht : 0 ≤ t) (E : ℝ) (hE : 0 ≤ E) (he : E ≤ e * Real.exp (t * W)) :
    ∀ a, need U F R W j D b e s E a ≤ (liftA t ((newFam U F R W j b e).lab a)).A := by
  have nn (a : F.ι) : 0 ≤ (liftA s (F.lab a)).A :=
    mul_nonneg (ha a) (Real.exp_pos _).le
  have pn (p : Particle F W) : 0 ≤ cost F R W D b s p := by
    cases p with
    | inl a => exact nn a
    | inr a => exact mul_nonneg (by positivity : 0 ≤ R^D) (FH.R6.CN.book0 (nn a.1) b)
  have pc (p : Particle F W) : cost F R W D b s p ≤ (liftA t (p.asLabel U F R W b)).A := by
    cases p with
    | inl a => exact carry _ (ha a) hst
    | inr a => exact dummy _ (ha a.1) (hm a.1) hr hst hp
  have prod (x y : ℝ) (m : ℕ) (hy : 0 ≤ y) (hx : x ≤ y * Real.exp (t*m)) :
      x * E ≤ y * e * Real.exp (t * ((m+W : ℕ) : ℝ)) := by
    apply le_trans (mul_le_mul hx he hE (mul_nonneg hy (Real.exp_pos _).le))
    push_cast
    rw [mul_add, Real.exp_add]
    exact le_of_eq (by ring)
  rintro (cl | a | ⟨k,a⟩)
  · let P := fun i => (cl.1.2 i).asLabel U F R W b
    change _ ≤ (cl.1.1.factorial : ℝ)⁻¹ * (∏ i, (P i).A) *
      Real.exp (t * ((∑ i, (P i).m : ℕ) : ℝ))
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun i _ => pn (cl.1.2 i)) (fun i _ => pc (cl.1.2 i)))
      (by positivity : 0 ≤ (cl.1.1.factorial : ℝ)⁻¹))
    change _ * (∏ i, (P i).A * Real.exp (t * (P i).m)) ≤ _
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← mul_assoc]
    push_cast
    exact le_rfl
  · exact carry _ (ha a.1) hst
  · fin_cases k
    · apply le_trans (carry _ (ha a.1) hst)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ W)) ht)) (ha a.1)
    · exact prod _ _ _ (ha a.1) (carry _ (ha a.1) hst)
    · have hb := FH.R6.CN.book0 (ha a.1) b
      exact prod _ (dA R b (F.lab a.1)) (F.lab a.1).m (by unfold dA; positivity)
        (dummy _ (ha a.1) (hm a.1) hr hst hp)
#print axioms step
end FH.B86A
