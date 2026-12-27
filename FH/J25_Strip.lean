/- The expected absolute flux through a strip, uniformly over all
   short lengths in the interval [1,N]. -/
import FH.J25_Step
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J25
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


lemma strip (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (hr : 1 ≤ r) (hrd : r ≤ Q.s) (hrn : r ≤ N)
    (inE : In Q k cp o E) (h : Band E i₀ r) :
    Paid S b Q lam k cp o E (size E i₀ * fee U a Q.s S.P.σ N) := by
  have f := fee_nonneg (σ:=S.P.σ) s.up s.ap (zero_lt_one.trans_le s.size)
    ((zero_lt_one.trans_le hr).trans_le hrn)
  obtain ⟨Φ,hs⟩ := s.rep
  obtain ⟨n,u⟩ := exists_nat_gt (size E i₀)
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero] at u
    linarith [h.len]
  | succ n ih =>
    by_cases v : size E i₀ ≤ 2*r
    · exact (short s hr hrd hrn inE (h.end v)).mono (mul_le_mul_of_nonneg_right h.len f)
    obtain ⟨a₁,a₂,a₃⟩ := floor hr
    have q : (⌊r⌋₊:ℝ) ≤ size E i₀ := by linarith
    have il : In Q k cp o (left E i₀ ⌊r⌋₊) := fun i t ht => (pieces_in q (inE i t ht)).1
    have ir : In Q k cp o (right E i₀ ⌊r⌋₊) := fun i t ht => (pieces_in q (inE i t ht)).2
    have l := short s hr hrd hrn il ((h.left a₂).end (by
      rw [left_size,if_pos rfl]; linarith))
    have u' : size (right E i₀ ⌊r⌋₊) i₀ < (n:ℝ) := by
      rw [right_size q,if_pos rfl]
      push_cast at u
      linarith
    have w := ih ir (h.right q (by linarith)) u'
    rw [right_size q,if_pos rfl] at w
    have np : 0 ≤ r/2 := by linarith
    refine (merge hs q h.axis (mul_nonneg np f) (mul_nonneg (sub_nonneg.mpr q) f)
      l w).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) f

end FH.J25
#print axioms FH.J25.strip
