/- All time slices together pay a single area term plus a boundary
   term linear in their number. -/
import FH.J30_Slice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J30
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

open FH.J23 (Frame)
variable {η σ : ℝ}


lemma pay (s : Frame P₀ c S Q a b lam C k cp U)
    (hp : 0 < η) (hu : η ≤ 1) (z : Across E i₀ r)
    (hr : r ≤ Q.s) (g : In Q k cp o E)
    (hd : 1 ≤ d) (h : (n:ℝ)*d = r) (hn : 0 < n) :
    J12.Cost S b Q lam (fun u t =>
      settled S.P E i₀ η d n lam (plot Q k cp o u t))
      (er (2*r * (2*U/η) * (r*a^2 + n*Q.s^S.P.σ))) := by
  have p := zero_lt_one.trans_le hd
  have u := zero_lt_one.trans_le s.size
  have q : d ≤ r := (le_mul_of_one_le_left p.le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans_eq h
  obtain ⟨Φ,hs⟩ := s.rep
  let y := size E i₀ * rate U η a Q.s S.P.σ d
  have cut (j) (hj : j ∈ Finset.range n) :
      J12.Cost S b Q lam (fun u t => due S.P (slice E d j) i₀ η d
        lam (plot Q k cp o u t)) (er y) := by
    have x := strip s hp hu hd (q.trans hr)
      (z.inside g p.le h (Finset.mem_range.mp hj)) (z.band p.le q j)
    rw [z.size] at x
    exact x
  refine (J23.add_cost hs cut (fun _ _ _ _ _ => due_meas _ _ _ _ _ _ _)).mono
    (fun _ _ _ => le_rfl) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have w := mul_le_mul_of_nonneg_right z.len.2 (rate_nn s.up hp a u S.P.σ hd)
  refine (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg n)).trans_eq ?_
  unfold rate
  rw [← h]
  ring

end FH.J30
#print axioms FH.J30.pay
