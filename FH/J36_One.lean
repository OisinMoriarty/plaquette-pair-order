import FH.J23_Split
import FH.J35_Total
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J36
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

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

open FH.J35 (mass bill base cold tariff Op)
open FH.J21 (budget number test factor extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}


def charge (P : Params) (D : ℝ) (lam : Record) (p : Box × Tile) :=
  if Bad P P.h₀ p.1 lam p.2 then mass D (p.2.width p.1) else 0

lemma one (P : Params) (m : ℕ) (W : Box) (lam : Record) (ℓ : List Ev)
    (p : Box × Tile) (u : 0 < tol P) (d : 0 < D) :
    tol P * charge P D (J10.read W lam ℓ) p ≤
      tol P * cold P m D W lam ℓ p + D * extra P m W ℓ p := by
  have z := mul_nonneg d.le (extra_nn P m W ℓ p)
  unfold charge cold flag tick
  split
  next h =>
    rw [and_iff_right h]
    split
    · simpa using z
    next l =>
      rw [mul_zero,mul_zero,zero_add]
      unfold mass
      calc
        _ ≤ tol P * (D * p.2.width p.1^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) u.le
        _ = D * (tol P * p.2.width p.1^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge l) d.le
  next h => simp [h,z]

end FH.J36
#print axioms FH.J36.one
