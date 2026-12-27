/-
FH.BP_Envelope. Integrate the time-independent envelope of the reverse tilt without measurability of the tilted kernel.
-/
import FH.BP_Reflect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.BR
variable {P : Params} {b : Fin 3 → ℝ} {Q : Box} {g M : ℝ} {Ψ : History → ℝ}

theorem poisson_mass (hb : n3 b ≤ 1) (Q : Box) (P : Params) :
    (∑' n : ℕ, ∑' ev : Fin n → FreeEvent, er (∏ i, B.okRate P b Q (ev i)) *
      ∫⁻ _ts in simplex Q n, (1 : ℝ≥0∞)) ≤ E (1056 * P.τ * Q.vol) := by
  let t := B.totRate P b Q * Q.len
  have ht : t ≤ 1056 * P.τ * Q.vol := by
    have et := mul_le_mul_of_nonneg_right (totRate_le P hb Q) Q.hlen.le
    unfold Box.vol
    dsimp only [t]
    linarith only [et]
  have e := mul_le_mul_left' (EPi_le_one P b Q (f:=fun _ => 1) (fun _ => le_rfl)) (E t)
  change E t * (E (-t) * _) ≤ _ at e
  rw [← mul_assoc,← E_add,add_neg_cancel,E_zero,one_mul,mul_one] at e
  exact e.trans (E_le ht)

def limit (P : Params) (M : ℝ) (Q : Box) : ℝ :=
  massC P.τ M * Q.vol + 1056 * P.τ * Q.vol

def major (P : Params) (M : ℝ) (Q : Box) (b : Fin 3 → ℝ)
    {n : ℕ} (ev : Fin n → FreeEvent) : ℝ≥0∞ :=
  E (massC P.τ M * Q.vol) * er (∏ i, B.okRate P b Q (ev i))

theorem major_ne (P : Params) (M : ℝ) (Q : Box) (b : Fin 3 → ℝ)
    {n : ℕ} (ev : Fin n → FreeEvent) : major P M Q b ev ≠ ⊤ :=
  ENNReal.mul_ne_top (E_ne _) ENNReal.ofReal_ne_top

theorem major_le (hb : n3 b ≤ 1) (Q : Box) (P : Params) (M : ℝ) :
    (∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ _ts in simplex Q n, major P M Q b ev) ≤ E (limit P M Q) := by
  unfold limit
  rw [E_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left' (poisson_mass hb Q P) _)
  simp only [← ENNReal.tsum_mul_left,lintegral_const,one_mul,major,mul_assoc]

theorem major_bound (hw : Window M P) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (hp : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol)) (w w' : Word) (pres : List Timed)
    {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' pres ts ev ≤ major P M Q b ev := by
  refine (FH.BP.weight_le hw hg hb hp w w' pres ts ev).trans ?_
  have h : er (g ^ B.nPin ev) ≤ 1 := ENNReal.ofReal_le_one.mpr (pow_le_one₀ hg hg1)
  refine (mul_le_mul_right' (mul_le_mul_right' h _) _).trans ?_
  rw [one_mul,mul_comm]
  exact le_rfl

#print axioms major_le
#print axioms major_bound
end FH.BP
