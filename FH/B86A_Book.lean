import FH.CN_KP2
open FH.C
noncomputable section
namespace FH.B86A
variable {M : PM} {g : ℝ}
def liftA (s : ℝ) (L : Label M g) : Label M g :=
  { L with A := L.A * Real.exp (s * L.m) }

theorem preserved (s : ℝ) (L : Label M g) (W : ℕ) :
    (liftA s L).π = L.π ∧ (liftA s L).f = L.f ∧ (liftA s L).ind = L.ind ∧
    (liftA s L).S = L.S ∧ (Elig W (liftA s L) ↔ Elig W L) :=
  ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩

def lifted (s : ℝ) (F : Fam M g) : Fam M g :=
  ⟨F.ι, fun a => liftA s (F.lab a)⟩
theorem cancel (s l b : ℝ) (L : Label M g) :
    (liftA s L).book b * Real.exp ((l-s) * L.m) =
      L.book b * Real.exp (l * L.m) := by
  change L.A * Real.exp (s * L.m) * Real.exp (-(b * L.fsum)) * _ = _
  unfold Label.book
  rw [mul_right_comm L.A, mul_assoc, ← Real.exp_add, show s * L.m + (l-s) * L.m = l * L.m by ring]

theorem siteBound {c : Cst} {F : Fam M g} {l K : ℝ} (s : ℝ) (h : BLe c F l K) :
    BLe c (lifted s F) (l-s) K := by
  intro z T hT
  exact le_trans (Finset.sum_le_sum fun a _ => (cancel s l c.c₀ (F.lab a)).le) (h z T hT)

variable {R s t b : ℝ} {W D : ℕ}
theorem carry (L : Label M g) (ha : 0 ≤ L.A) (hst : s ≤ t) :
    (liftA s L).A ≤ (liftA t L).A :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (by positivity))) ha
theorem dummy (L : Label M g) (ha : 0 ≤ L.A) (hm : W ≤ L.m)
    (hr : 1 ≤ R) (hst : s ≤ t) (hp : R^D ≤ Real.exp ((t-s)*W)) :
    R^D * (liftA s L).book b ≤ dA R b L * Real.exp (t * L.m) := by
  have hb := FH.R6.CN.book0 ha b
  have e : (liftA s L).book b = L.book b * Real.exp (s * L.m) := mul_right_comm _ _ _
  have he := hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hm) (sub_nonneg.mpr hst)))
  rw [e]
  calc
    _ ≤ Real.exp ((t-s)*L.m) * (L.book b * Real.exp (s*L.m)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = L.book b * Real.exp (t*L.m) := by
      rw [mul_left_comm, ← Real.exp_add, show (t-s)*L.m + s*L.m = t*L.m by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (by nlinarith [(one_le_pow₀ hr : 1 ≤ R^6)] : 1 ≤ 6 * R^6)) (Real.exp_pos _).le
theorem residual {C K l : ℝ} (hc : 0 ≤ C) (hk : C ≤ K) (hr : 1 ≤ R)
    (hp : R^D ≤ Real.exp ((t-s)*W)) :
    C * R^(D+12) * Real.exp (-((l-s)*W)) ≤
      K * R^12 * Real.exp (-(l*W)) * Real.exp (t*W) := by
  rw [pow_add, show -((l-s)*(W:ℝ)) = -(l*W)+s*W by ring, Real.exp_add]
  calc
    _ = C * R^D * (R^12 * Real.exp (-(l*W)) * Real.exp (s*W)) := by ring
    _ ≤ K * Real.exp ((t-s)*W) * (R^12 * Real.exp (-(l*W)) * Real.exp (s*W)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hk hp (by positivity) (hc.trans hk)) (by positivity)
    _ = _ := by
      rw [show t*(W:ℝ) = (t-s)*W+s*W by ring, Real.exp_add]
      ring

#print axioms preserved
#print axioms cancel
#print axioms siteBound
#print axioms carry
#print axioms dummy
#print axioms residual
end FH.B86A
