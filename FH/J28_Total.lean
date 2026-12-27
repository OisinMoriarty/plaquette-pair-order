/- The averaged sum of deviations for a fixed collection of levels.
   Each slot is retained, even if two slots describe the same tile. -/
import FH.J28_Small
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


lemma total_bound (s : Frame P₀ c S Q a b lam C k cp U)
    (l : L ≤ levels S.P Q.s k) (o : Site)
    (np : 0 < n) (hs : 16 < floorSize Q.s k / 4)
    (hf : (n:ℝ)+1 ≤ floorSize Q.s k / 2)
    (hr : (n:ℝ)+1 ≤ least k L * Q.s)
    (he : 0 ≤ ε) (dp : 0 < D) (hm : D ≤ floorSize Q.s k/4) (hl : D ≤ (n:ℝ)/2)
    (f : Tests S b Q lam a v D ε)
    (u : J27.charge U a Q.s S.P.σ v n ε ≤ ρ * (a * Q.s^2)) :
    J12.Cost S b Q lam (total S.P Q k s.hk cp lam o a v L)
      (er (((allSlots k L).card:ℝ) * (ρ * (a * Q.s^2)))) := by
  obtain ⟨Φ,hy⟩ := s.rep
  let g := fun q : Idx => gapLine S.P Q k s.hk cp lam o a v q.1 q.2
  have h (q : Idx) (hq : q ∈ allSlots k L) :
      J12.Cost S b Q lam (g q) (er (ρ*(a*Q.s^2))) := by
    obtain ⟨hj,i⟩ := Finset.mem_sigma.mp hq
    have p := Finset.mem_range.mp hj
    have z := hr.trans (radius_ge s.room.1.le k p.le)
    exact (slot_bound s (p.trans_le l) i o np hs hf z he dp hm hl f).mono
      (fun _ _ _ => le_rfl) (ENNReal.ofReal_le_ofReal u)
  have y := J23.add_cost hy h (fun _ _ _ _ _ => J27.gap_meas _ _ _ _ _ _ _ _ _ _ _ _ _)
  simpa only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using y

end FH.J28
#print axioms FH.J28.total_bound
