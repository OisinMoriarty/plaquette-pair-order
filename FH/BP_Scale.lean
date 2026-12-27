/-
FH.BP_Scale. Concrete damping rate and short-gap threshold. The bounds use only cubic volume, the total label rate, and the size of the cap list.
-/
import FH.BP_Slots
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {P : Params} {X : Fixd} {Q : Box} {D : ℝ} {b : Fin 3 → ℝ}

def speed (τ : ℝ) := 16*(1056*τ*4)+1
def gap (D : ℝ) := 1/D^12
def overhead (τ M : ℝ) := 8*(1+massC τ M) + speed τ + 1

theorem speed_pos {τ : ℝ} (t : 0 < τ) : 0 < speed τ := by unfold speed; positivity
theorem overhead_pos {τ : ℝ} (t : 0 < τ) (M : ℝ) : 0 < overhead τ M := by
  unfold overhead massC speed; positivity
theorem gap_pos (h : 0 < D) : 0 < gap D := by unfold gap; positivity

theorem sized (hc : Q.IsCube) (h : 256 ≤ Q.s) : S8.Sized Q.s Q := by
  obtain ⟨_,r,e⟩ := cube_L hc h
  exact ⟨by rw [hc.2.2.2];linarith, by rw [hc.2.2.2];linarith,by linarith,by rw [← e];linarith⟩

theorem damping (hc : Q.IsCube) (h : 256 ≤ Q.s) (hb : n3 b ≤ 1) (P : Params) :
    16 * B.totRate P b Q ≤ speed P.τ * Q.s^2 := by
  have m := sized hc h
  have t := P.hτ
  have z := mul_le_mul m.x m.y (Nat.cast_nonneg _) (by positivity)
  have y := mul_le_mul_of_nonneg_left z (show 0 ≤ 1056*P.τ by positivity)
  unfold speed
  linarith only [BR.totRate_le P hb Q,y,sq_nonneg Q.s]

theorem slot_small (hc : Q.IsCube) (h : 2 ≤ Q.s) {τ : ℝ} (t : 0 < τ)
    (d : 1202 * speed τ ≤ Q.s) :
    (2 + 4*(slots Q).length) * gap Q.s * (speed τ * Q.s^2) ≤ 1 := by
  have q : 1 ≤ Q.s := by linarith
  have y : 2 + 4*((slots Q).length:ℝ) ≤ 1202*Q.s^7 :=
    by linarith only [slots_size hc h,one_le_pow₀ (n:=7) q]
  have p := speed_pos t
  have u : 1202*speed τ ≤ Q.s^3 := d.trans (le_self_pow₀ q (by norm_num))
  unfold gap
  have e : 0 < Q.s^12 := by positivity
  rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ e,one_mul]
  linarith only [mul_le_mul_of_nonneg_right y (show 0 ≤ speed τ*Q.s^2 by positivity),
    mul_le_mul_of_nonneg_right u (show 0 ≤ Q.s^9 by positivity)]

theorem over (hc : Q.IsCube) (h : 256 ≤ Q.s) (P : Params) (M : ℝ) :
    (1+massC P.τ M)*Q.vol + speed P.τ*Q.s^2*Q.len + 1 ≤ overhead P.τ M * Q.s^3 := by
  have t := P.hτ
  have e := mul_le_mul_of_nonneg_left (size_vol (sized hc h))
    (show 0 ≤ 1+massC P.τ M by unfold massC; positivity)
  rw [hc.2.2.2]
  unfold overhead
  linarith only [e,one_le_pow₀ (n:=3) (show 1 ≤ Q.s by linarith)]

theorem delta (hX : FixOk X) (p : SameP X.P₀ P) (hD : 1 ≤ D) : D^(-P.δ) ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos hD
  unfold Params.δ
  rw [p.2.2.1]
  linarith [hX.g11.1]

theorem target_price (hX : FixOk X) (p : SameP X.P₀ P) (hD : 1 ≤ D) (H : ℝ≥0∞) :
    D^(-P.δ) * TT P H D ≤ D^3 := by
  have θ : 0 < P.θ₁ := by rw [p.2.2.2.2.1];linarith [hX.g11.1,hX.g11.2.2.2.2.1]
  have γ : 0 < P.γ := by rw [p.2.1];rw [p.2.2.2.2.1] at θ;linarith [hX.g12.2.2]
  have a : amp P H D ≤ 1 := max_le (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith))
    ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)))
  have aa : 0 ≤ amp P H D := (Real.rpow_nonneg (by linarith : 0 ≤ D) _).trans (le_max_left _ _)
  unfold TT
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (mul_le_one₀ (delta hX p hD) (sq_nonneg _) (pow_le_one₀ aa a))

#print axioms target_price
#print axioms slot_small
end FH.BP
