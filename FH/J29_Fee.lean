/- The two parts of the transverse strip fee. The lower order part
   uses the available strict inequality 2+σ < 3-2γ. -/
import FH.J29_Choice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J29
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}

open FH.J28
variable {g : ℕ → V3_D → ℝ} {Y : V3_D}


lemma residual {σ : ℝ} (p : 0 < a) (q : 0 < d)
    (h : 16 * (1+U) * d^(2+σ) ≤ ρ/4 * (a^2*d^3)) :
    16 * (1+U) * (d * (d^σ/a)) ≤ ρ/4 * (a*d^2) := by
  rw [Real.rpow_add q,Real.rpow_two] at h
  apply le_of_mul_le_mul_right _ (mul_pos p q)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · field_simp
  · ring

lemma bill {σ : ℝ} (p : 0 < a) (q : 0 < d) (u : 0 < U)
    (e : Choice k L l ρ U) (w : (n:ℝ)+1 ≤ 4 * floorSize d l)
    (h : 16 * (1+U) * d^(2+σ) ≤ ρ/4 * (a^2*d^3)) :
    J26.cost U a d σ n ≤ ρ/2 * (a*d^2) := by
  rw [scale_mul] at w
  have m := mul_le_mul_of_nonneg_left w
    (show 0 ≤ 16*(1+U)*(a*d) by positivity)
  have b := mul_le_mul_of_nonneg_right e.bill (by positivity : 0 ≤ a*d^2)
  have r := residual p q h
  unfold J26.cost J25.fee
  linarith only [m,b,r]

lemma round_ok (p : 0 < a) (q : 0 < d) (np : 0 < (n:ℝ))
    (h : 2000*n3 v ≤ ρ/4*n) :
    roundPrice a d v n ≤ ρ/4 * (a*d^2) := by
  unfold roundPrice
  rw [div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*d^2 by positivity)]

lemma test_ok (p : 0 < a) (q : 0 < d) (rp : 0 < ρ)
    (np : 0 < (n:ℝ)) (h : floorSize d l ≤ n) :
    (n:ℝ)⁻¹*(eps ρ l*a*d^3) ≤ ρ/4 * (a*d^2) := by
  rw [scale_mul] at h
  unfold eps
  rw [inv_mul_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ρ/4 * (a*d^2) by positivity)]

end FH.J29
#print axioms FH.J29.bill
