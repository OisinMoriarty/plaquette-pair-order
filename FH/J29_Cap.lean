/- A sufficient finite collection of tests and estimates for one
   placement-averaged coarse trace bound. -/
import FH.J29_Fee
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


lemma cap (s : Frame P₀ c S Q a b lam C k cp U)
    (bp : 0 < β) (rp : 0 < ρ)
    (bound : ((allSlots k L).card:ℝ)*(β^2/least k L) ≤ ω/2)
    (card : ((allSlots k L).card:ℝ)*ρ ≤ β/64)
    (ch : Choice k L l ρ U) (lev : L ≤ levels S.P Q.s k)
    (hs : 16 < floorSize Q.s k/4)
    (big : 1 ≤ floorSize Q.s l)
    (v0 : 2000*n3 v ≤ ρ/4 * floorSize Q.s l)
    (rem : 16*(1+U)*Q.s^(2+S.P.σ) ≤ ρ/4 * (a^2*Q.s^3))
    (f : Tests S b Q lam a v (floorSize Q.s l) (eps ρ l)) (o : Site) :
    J12.Cost S b Q lam (J23.over S.P a ω v Q k s.hk cp lam o (Finset.range L))
      (er (1/64)) := by
  let n := depth Q.s l
  have dp := s.room.1
  have hp := s.ap
  obtain ⟨np,h1,h2⟩ := deep big
  have nn : 0 < (n:ℝ) := by exact_mod_cast np
  have p : floorSize Q.s l ≤ n := by
    unfold n
    linarith
  have a₁ := (round_ok hp dp nn
    (v0.trans (mul_le_mul_of_nonneg_left p (by positivity))))
  have a₂ := test_ok hp dp rp nn p
  have a₃ := bill hp dp s.up ch h2 rem
  have low : 8 * floorSize Q.s l ≤ floorSize Q.s k := by
    rw [scale_mul,scale_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ch.small dp.le
  have short : 4 * floorSize Q.s l ≤ least k L * Q.s := by
    rw [scale_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ch.short dp.le
  have hε : 0 ≤ eps ρ l := (mul_pos (by positivity) (scale_pos _)).le
  refine markov dp hp bp bound card
    (total_bound s lev o np hs (by linarith) (h2.trans short) hε
      (zero_lt_one.trans_le big) (by linarith) (by linarith) f ?_)
  unfold J27.charge
  unfold n at a₁ a₂
  linarith only [a₁,a₂,a₃]

end FH.J29
#print axioms FH.J29.cap
