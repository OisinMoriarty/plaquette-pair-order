/-
Fixed-point arithmetic for the second H19 inequality and the connected
items. C and U are microscopic constants in the exact and residual bounds.
Every exponent-dependent cost in the second inequality has a factor δ.
-/
import FH.J86S_H19Rate
noncomputable section
namespace FH.J86S

/-- m is the coefficient normalization, F a uniform column bound,
T the number of cells per unit β, H the first H19 constant,
and K the constant in H19(iii). -/
def rateC (m F T H K : ℝ) : ℝ :=
  m * H + (16 * m * F) * (2*T + H) + K + (64 * m * F^2) * (2*T)

/-- A common constant for the four connected contributions. -/
def linkedC (m F T : ℝ) : ℝ :=
  16*m + (128*m*F + 1024*m*F^2) * (2*T + 1)

variable {m F T H K δ A B V J M C U η exact3 i ii iii iv : ℝ}

theorem rateC_nonneg (hm : 0 ≤ m) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (hh : 0 ≤ H) (hk : 0 ≤ K) : 0 ≤ rateC m F T H K := by
  unfold rateC
  positivity

theorem linkedC_nonneg (hm : 0 ≤ m) (hf : 0 ≤ F) (ht : 0 ≤ T) :
    0 ≤ linkedC m F T := by
  unfold linkedC
  positivity

/-- V = Nβ, J = N times the number of rescaled cells, M = HR.MM.
It suffices to control the upper side of the expansion with signed
corrections. The residual is left visible. -/
theorem h19_raw (hm : 0 ≤ m) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (hk : 0 ≤ K) (hd : 0 ≤ δ) (hv : V ≤ M) (hj : J ≤ T * V)
    (hb : B ≤ H * M)
    (h1 : |i| ≤ m * δ * B)
    (h2 : |ii| ≤ (16*m*F) * δ * (2*J+B))
    (h3 : |iii| ≤ K * δ * V)
    (h4 : |iv| ≤ (64*m*F^2) * δ * (2*J))
    (he : A + i + ii + iii + iv - exact3 ≤ η) (hc : exact3 ≤ C * M) :
    A ≤ (C + rateC m F T H K * δ) * M + η := by
  have hJ : 2*J ≤ 2*T*M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left hv ht)) (by norm_num)
  have h1' := (abs_le.mp h1).1
  have h2' := (abs_le.mp h2).1
  have h3' := (abs_le.mp h3).1
  have h4' := (abs_le.mp h4).1
  have e1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ m*δ by positivity)
  have e2 := mul_le_mul_of_nonneg_left (add_le_add hJ hb) (show 0 ≤ (16*m*F)*δ by positivity)
  have e3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ K*δ by positivity)
  have e4 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (64*m*F^2)*δ by positivity)
  unfold rateC
  linarith only [he,hc,h1',h2',h3',h4',e1,e2,e3,e4]

theorem h19_absorb (hm : 0 ≤ m) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (hk : 0 ≤ K) (hd : 0 ≤ δ) (hv : V ≤ M) (hj : J ≤ T * V)
    (hb : B ≤ H * M)
    (h1 : |i| ≤ m * δ * B)
    (h2 : |ii| ≤ (16*m*F) * δ * (2*J+B))
    (h3 : |iii| ≤ K * δ * V)
    (h4 : |iv| ≤ (64*m*F^2) * δ * (2*J))
    (he : A + i + ii + iii + iv - exact3 ≤ η) (hc : exact3 ≤ C * M)
    (hu : 0 ≤ U) (hη : η ≤ U * V) :
    A ≤ ((C + U) + rateC m F T H K * δ) * M := by
  have h := h19_raw hm hf ht hk hd hv hj hb h1 h2 h3 h4 he hc
  have hr := hη.trans (mul_le_mul_of_nonneg_left hv hu)
  linarith only [h, hr]

/-- The coefficient choices are uniform and do not use V, B or δ. -/
theorem linkedC_bounds (hm : 0 ≤ m) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (hd : 0 ≤ δ) (hv : 0 ≤ V) (hb : 0 ≤ B) (hj : J ≤ T * V) :
    (16*m) * δ * B ≤ linkedC m F T * δ * B ∧
    (128*m*F) * δ * (2*J+B) ≤ linkedC m F T * δ * (V+B) ∧
    (1024*m*F^2) * δ * (2*J) ≤ linkedC m F T * δ * (V+B) := by
  let D := 128*m*F + 1024*m*F^2
  have D0 : 0 ≤ D := by unfold D; positivity
  have h1 : 16*m ≤ linkedC m F T := le_add_of_nonneg_right (by positivity)
  have h2 : D * (2*T+1) ≤ linkedC m F T := le_add_of_nonneg_left (by positivity)
  have hJ : 2*J+B ≤ (2*T+1)*(V+B) := by linarith only [hj,hv,mul_nonneg ht hb]
  have hlin : ∀ x y : ℝ, 0 ≤ x → x ≤ D → y ≤ 2*J+B →
      x*δ*y ≤ linkedC m F T * δ * (V+B) := by
    intro x y hx hx' hy
    calc
      _ ≤ x*δ*((2*T+1)*(V+B)) := mul_le_mul_of_nonneg_left (hy.trans hJ) (by positivity)
      _ ≤ D*δ*((2*T+1)*(V+B)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx' hd) (by positivity)
      _ = (D*(2*T+1))*δ*(V+B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hd) (by positivity)
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd) hb,
    hlin _ _ (by positivity) (le_add_of_nonneg_right (by positivity)) le_rfl,
    hlin _ _ (by positivity) (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right hb)⟩

end FH.J86S
#print axioms FH.J86S.rateC_nonneg
#print axioms FH.J86S.linkedC_nonneg
#print axioms FH.J86S.h19_raw
#print axioms FH.J86S.h19_absorb
#print axioms FH.J86S.linkedC_bounds
