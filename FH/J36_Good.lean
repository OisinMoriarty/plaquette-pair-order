import FH.J36_One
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


lemma good (g : Grid P V k) (v : J21.budget P a V.s < (V.s^P.ζ)^3)
    (c : ∑ p ∈ coreTiles P V k, charge P (V.s^P.ζ) lam p ≤ J21.budget P a V.s) :
    J23.Six P a V k lam := by
  let D := V.s^P.ζ
  have d : 0 < D := Real.rpow_pos_of_pos (V.hlen.trans_eq g.t) _
  have w (p) (h : p ∈ coreTiles P V k) : 0 ≤ p.2.width p.1 := by
    linarith [(J21.member g h).2.2.2.width]
  have big (p) (h : p ∈ coreTiles P V k) (b : Bad P P.h₀ p.1 lam p.2) :
      p.2.width p.1 < D := by
    have l := (Finset.single_le_sum (f:=charge P D lam)
      (fun i hi => show 0 ≤ charge P D lam i by
        unfold charge mass; split <;> have := w i hi <;> positivity) h).trans_lt (c.trans_lt v)
    by_contra! y
    rw [charge,if_pos b,mass,min_eq_left y] at l
    exact (not_le.mpr l) (calc
      D^3 = D * D^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le y 2) d.le)
  refine ⟨big,le_trans (le_of_eq ?_) c⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold charge mass
  split
  next b => rw [min_eq_right (big p hp b).le]; ring
  · rfl

end FH.J36
#print axioms FH.J36.good
