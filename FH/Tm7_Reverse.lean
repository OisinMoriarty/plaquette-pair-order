/-
FH.Tm7_Reverse. The reverse field estimate pays for the skew correction while retaining g raised to the absolute net count.
-/
import FH.Tm7_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
theorem c_boost (P : Params) (Q : Box) :
    massC P.τ 49 * Q.vol ≤ massC (boosted P).τ 49 * Q.vol := by
  have h : P.τ ≤ Real.exp 1 * P.τ := le_mul_of_one_le_left P.hτ.le
    (Real.one_le_exp (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (by unfold Box.vol;have := Q.hlen;positivity)
  unfold massC
  simp only [boosted]
  gcongr

theorem reverse_bound (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6)
    (hw : WellFormed Q lam) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    E n * weight P g b 0 Q lam.wlo lam.whi lam.timed ts ev ≤
      (er g ^ (netCount Q lam).natAbs) * major (boosted P) 49 Q b ev := by
  let P' := { P with ε₀ := 1 }
  have ok : Window 49 P' := by
    have a : |P.ν-1| ≤ 7 := by rw [abs_le] at *;constructor <;> linarith
    exact ⟨zero_le_one,le_rfl,by dsimp [P'];linarith,
      by dsimp [P'];nlinarith [abs_nonneg (P.ν-1)]⟩
  have hΦ : ∀ h, |(0:History → ℝ) h| ≤ P'.ε₀ * (3 * Q.vol) := by
    intro h
    simp only [Pi.zero_apply,abs_zero,P',one_mul]
    unfold Box.vol;have := Q.hlen;positivity
  by_cases z : weight P g b 0 Q lam.wlo lam.whi lam.timed ts ev = 0
  · rw [z,mul_zero];exact zero_le _
  have m : er (g ^ B.nPin ev) ≤ er g ^ (netCount Q lam).natAbs := by
    rw [← ENNReal.ofReal_pow hg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hg hg1 (compulsory hw z))
  have y : weight P g b 0 Q lam.wlo lam.whi lam.timed ts ev ≤
      er (g ^ B.nPin ev) * rates P b Q ev * E (massC P.τ 49 * Q.vol) :=
    BP.weight_le ok hg hb hΦ lam.wlo lam.whi lam.timed ts ev
  refine le_trans (mul_le_mul_left' (y.trans (mul_le_mul'
    (mul_le_mul_right' m _) (E_le (c_boost P Q)))) _) ?_
  change _ ≤ _ * (E _ * rates (boosted P) b Q ev)
  rw [boost]
  exact le_of_eq (by ring)

#print axioms reverse_bound
end FH.Tm7
