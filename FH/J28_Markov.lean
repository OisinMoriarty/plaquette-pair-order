/- Markov's inequality once for the finite part of the trace. -/
import FH.J28_Total
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J28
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


lemma markov (hp : 0 < Q.s) (pa : 0 < a) (bp : 0 < β)
    (bound : ((allSlots k L).card:ℝ)*(β^2/least k L) ≤ ω/2)
    (scale : ((allSlots k L).card:ℝ)*ρ ≤ β/64)
    (h : J12.Cost S b Q lam (total S.P Q k hk cp lam o a v L)
      (er (((allSlots k L).card:ℝ)*(ρ*(a*Q.s^2))))) :
    J12.Cost S b Q lam (J23.over S.P a ω v Q k hk cp lam o (Finset.range L))
      (er (1/64)) := by
  let x := β*a*Q.s^2
  have p : 0 < x := by unfold x; positivity
  refine (h.mul (er (1/x)) ENNReal.ofReal_ne_top).mono (fun u t _ => J11.hist_mono fun ℓ => ?_) ?_
  · unfold J23.over
    by_cases g : total S.P Q k hk cp lam o a v L u t ℓ ≤ er x
    · rw [FH.HX.Sh.ind_f (not_lt.mpr (small hp pa bp bound g))]
      exact zero_le _
    · refine (FH.HX.Sh.ind_le _).trans (le_trans ?_ (mul_le_mul_left' (le_of_not_ge g) _))
      rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ p.ne',ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,div_le_iff₀ p,one_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right scale (show 0 ≤ a * Q.s^2 by positivity)).trans_eq
      (by unfold x;ring)

end FH.J28
#print axioms FH.J28.markov
