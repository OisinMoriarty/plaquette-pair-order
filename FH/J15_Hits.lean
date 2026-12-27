/- The rigid grid has crossing probability at most C(ξ,cp)/d
   for each prescribed bond, uniformly over continuous phases. -/
import FH.J15_Event
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}


def price (k cp : ℕ) := 4*2^(k+1)*(cp:ℝ)

lemma line_bound (h : Room d k cp) :
    2 ≤ ns d k cp * er (price k cp/d) := by
  have p : 0 < (cp:ℝ) := by exact_mod_cast h.2.1
  have u := h.counts.2
  rw [floorSize,div_div,div_le_iff₀ (by positivity)] at u
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hp := h.1
  suffices (2:ℝ) ≤ ns d k cp * (price k cp/d) by
    simpa using ENNReal.ofReal_le_ofReal this
  rw [← mul_div_assoc,le_div_iff₀ hp]
  unfold price
  linarith

lemma hits (h : Room Q.s k cp) (o : Site) (e : FreeEvent) :
    (∑ i : Draw Q.s k cp, FH.HX.Sh.ind (near Q k cp o i e)) ≤
      Fintype.card (Draw Q.s k cp) * er (price k cp/Q.s) := by
  let m := ns Q.s k cp
  let n := nt Q.s k
  have bd (L : ℕ) (x y : ℤ) :=
    (lines m L k cp h.2.1 x y).trans (line_bound h)
  cases e with
  | pin => simp [near,FH.HX.Sh.ind]
  | move x hor =>
    cases hor
    · have v := mul_le_mul_left' (mul_le_mul_right' (bd Q.L2 o.2 x.2) (n:ℝ≥0∞)) (m:ℝ≥0∞)
      refine le_trans ?_ (v.trans_eq ?_)
      · simp [Draw,near,Fintype.sum_prod_type,m,n,← Finset.mul_sum,mul_comm]
      · simp only [Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,m,n];ring
    · have v := mul_le_mul_right' (bd Q.L1 o.1 x.1) ((m:ℝ≥0∞)*n)
      refine le_trans ?_ (v.trans_eq ?_)
      · simp [Draw,near,Fintype.sum_prod_type,m,n,← Finset.mul_sum,mul_comm,mul_assoc]
      · simp only [Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,m,n];ring

end FH.J15
#print axioms FH.J15.hits
