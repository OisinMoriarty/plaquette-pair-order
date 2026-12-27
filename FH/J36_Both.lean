import FH.J36_Good
import FH.J36_Seen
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
open FH.J21 (extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}


lemma both {i : Draw Q.s k cp} (s : Frame P₀ c S Q a b lam C k cp U)
    (reg : J20.Valid Q.L1 ℓ) (hr : Real.exp 1 ≤ threshold S.P Q.L1)
    (u : er (2/J21.budget S.P a Q.s) *
      er (base S.P Q.L1 (plot Q k cp o i θ) k s.hk lam ℓ) < 1)
    (h : er (1/tol S.P) * J21.test S.P Q a k cp o i θ ℓ < 1) :
    let V := plot Q k cp o i θ
    ∑ p ∈ coreTiles S.P V k, charge S.P (Q.s^S.P.ζ) (J10.read (coreBox V k s.hk) lam ℓ) p ≤
      J21.budget S.P a Q.s := by
  intro V
  let η := tol S.P
  let W := coreBox V k s.hk
  let B := J21.budget S.P a Q.s
  let D := Q.s^S.P.ζ
  have z := s.room.1
  have y := s.ap
  have d : 0 < η := (tolerance s).1
  have p : 0 < D := by unfold D; positivity
  have bu : 0 < B := by unfold B J21.budget; positivity
  change er (2/B) * er (base S.P Q.L1 V k s.hk lam ℓ) < 1 at u
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_lt_one,
    div_mul_eq_mul_div,div_lt_iff₀ bu,one_mul] at u
  have cov := J21.grid s.toSample s.grain o i θ
  have sum := Finset.sum_le_sum (s:=coreTiles S.P V k)
    (fun v _ => one S.P Q.L1 W lam ℓ v d p)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at sum
  refine (le_of_mul_le_mul_left ?_ d)
  refine (sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (J21.all_extra cov s.hk ℓ) p.le))).trans ?_
  let r := (J21.number S.P Q.s k:ℝ) * seen S.P Q k cp o i ℓ
  have q : 3*D*r ≤ B*η := bound_seen s reg hr h
  change η * base S.P Q.L1 V k s.hk lam ℓ + D*r ≤ η*B
  linarith [mul_lt_mul_of_pos_left u d, mul_pos bu d]

end FH.J36
#print axioms FH.J36.both
