/- Mean number of ordinary crossings at the translated core. -/
import FH.J15_Hits
import FH.J14_Cost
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

open FH.J14 (Sample)

def tickets (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp)
    (ℓ : List Ev) := (ℓ.map (fun y => FH.HX.Sh.ind (near Q k cp o i y.2))).sum

lemma charges (Q : Box) (hk : 5 ≤ k) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ)
    (ℓ : List Ev) :
    er (hv (coreBox (plot Q k cp o i t) k hk) ℓ).length ≤ tickets Q k cp o i ℓ := by
  let B := coreBox (plot Q k cp o i t) k hk
  have bound (y : Ev) : ((hv1 B y).length:ℝ≥0∞) ≤ FH.HX.Sh.ind (near Q k cp o i y.2) := by
    by_cases hc : Kc B y.1 y.2
    · rw [ind_t (crossing hk hc)]
      exact_mod_cast hv_size B y
    · have eq : hv1 B y = [] := not_not.1 hc
      rw [eq];simp
  rw [ENNReal.ofReal_natCast]
  induction ℓ with
  | nil => simp [hv,tickets]
  | cons y ℓ ih =>
    simp only [hv,List.flatMap_cons,List.length_append,Nat.cast_add,tickets,List.map_cons,
      List.sum_cons]
    exact add_le_add (bound _) ih

lemma cnt (h : Room Q.s k cp) (o : Site) (ℓ : List Ev) :
    (∑ i, tickets Q k cp o i ℓ) ≤ Fintype.card (Draw Q.s k cp) * er (price k cp/Q.s) *
      J14.length ℓ := by
  induction ℓ with
  | nil => simp [tickets,J14.length]
  | cons y ℓ ih =>
    simp only [tickets,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      J14.length,List.length_cons,Nat.cast_add,Nat.cast_one,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_one,
      mul_add,mul_one]
    rw [add_comm _ (Fintype.card _ * er _)]
    exact add_le_add (hits h o _) ih

lemma estimates (h : Room Q.s k cp) (s : Sample P₀ c S Q a b lam C) (o : Site) :
    J12.Cost S b Q lam (fun i _ => tickets Q k cp o i)
      (er (price k cp/Q.s) * er (2*(J14.rate P₀ c C*Q.s^3))) := by
  let y := (Fintype.card (Draw Q.s k cp):ℝ≥0∞) * er (price k cp/Q.s)
  have hy : y ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top
  refine s.fixed (p := tickets Q k cp o) (fun _ _ _ => le_rfl) ?_
  refine (J11.hist_mono (cnt h o)).trans ?_
  rw [J11.hist_mul hy]
  exact (mul_le_mul_left' s.mean y).trans_eq (by unfold y;ring)

end FH.J15
#print axioms FH.J15.cnt
