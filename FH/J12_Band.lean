/- An interval of length u catches at most twice u points when
   u is at least one and the arithmetic progression has step ≥ 1. -/
import FH.J12_Plot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {x y z' u v' w : ℝ}
open FH.HX.Sh (ind_t ind_f ind_and)


def band (x u t : ℝ) := FH.HX.Sh.ind (x ≤ t ∧ t ≤ x+u)

lemma count_card (h : 1 ≤ u) (v : Fin n → ℝ)
    (step : ∀ i j, i ≤ j → (j.val:ℝ) - i.val ≤ v j - v i) :
    (((Finset.univ.filter fun i => x ≤ v i ∧ v i ≤ x+u).card:ℕ):ℝ) ≤ 2*u := by
  let s := Finset.univ.filter fun i => x ≤ v i ∧ v i ≤ x+u
  change (s.card:ℝ) ≤ _
  rcases s.eq_empty_or_nonempty with he|hs
  · rw [he];simp;linarith
  let a := s.min' hs
  have am : a ∈ s := Finset.min'_mem s hs
  have lo := (Finset.mem_filter.1 am).2.1
  have first (i : Fin n) (hi : i ∈ s) : a.val ≤ i.val :=
    Finset.min'_le s i hi
  have size : s.card ≤ (Finset.range (⌊u⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i.val - a.val)
      (fun i hi => ?_) (fun i hi j hj eq => ?_)
    · have le := first i hi
      have li := step a i le
      have up := (Finset.mem_filter.1 hi).2.2
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [Nat.cast_sub le]
      linarith
    · apply Fin.ext
      have a1 := first i hi
      have a2 := first j hj
      change i.val - a.val = j.val - a.val at eq
      omega
  rw [Finset.card_range] at size
  have b : (s.card:ℝ) ≤ (⌊u⌋₊:ℝ)+1 := by exact_mod_cast size
  linarith [Nat.floor_le (zero_le_one.trans h)]

lemma count (x : ℝ) (h : 1 ≤ u) (v : Fin n → ℝ)
    (step : ∀ i j, i ≤ j → (j.val:ℝ) - i.val ≤ v j - v i) :
    (∑ i, band x u (v i)) ≤ er (2*u) := by
  have k := count_card (x:=x) h v step
  have q : (∑ i, band x u (v i)) =
      (∑ _ ∈ Finset.univ.filter (fun i => x ≤ v i ∧ v i ≤ x+u), (1 : ℝ≥0∞)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases t : x ≤ v i ∧ v i ≤ x+u <;> simp [t,band,FH.HX.Sh.ind]
  rw [q]
  simpa using ENNReal.ofReal_le_ofReal k

end FH.J12
#print axioms FH.J12.count
