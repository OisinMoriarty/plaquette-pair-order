/- The actual set of forbidden time planes and its integrated cost. -/
import FH.J16_Spots
import FH.J15_Clock
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}

open FH.HX.Cu.J9

def at0 (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) (m : ℕ) :=
  tplane (plot Q k cp o i 0) (lastLevel P.B Q.s) m

lemma at0_eq (P : Params) (Q : Box) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (m : ℕ) (t : ℝ) :
    tplane (plot Q k cp o i t) (lastLevel P.B Q.s) m = t + at0 P Q k cp o i m := by
  simp [at0,tplane,plot,add_assoc]

def bad (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ)
    (ℓ : List Ev) :=
  ∑ m ∈ Finset.range (2^lastLevel P.B Q.s + 1), bill (qAp P Q.s) (at0 P Q k cp o i m) t ℓ

lemma bad_joint (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) :
    Joint (bad P Q k cp o i) :=
  fun n e => Finset.measurable_sum _ fun _ _ => bill_joint _ _ n e

lemma bill_hit {y : Ev} {q x : ℝ} (hy : y ∈ ℓ) (h : |y.1-(θ+x)| < q) :
    1 ≤ bill q x θ ℓ := by
  have p : spot q (y.1-x) θ = 1 := by
    refine ind_t ?_
    obtain ⟨u,v⟩ := abs_lt.mp h
    exact ⟨by linarith,by linarith⟩
  unfold bill
  rw [←p]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨y,hy,rfl⟩)

lemma avoid (h : Moves Q ℓ) (sr : Srt ℓ) {i : Draw Q.s k cp}
    (small : bad P Q k cp o i θ ℓ < 1) (B : Box) (lam : Record) :
    let V := plot Q k cp o i θ
    let r := J10.read B lam ℓ
    r.clock.Nodup ∧ ∀ t ∈ r.clock, ∀ m ≤ 2 ^ lastLevel P.B V.s,
      qAp P V.s ≤ |t - tplane V (lastLevel P.B V.s) m| := by
  intro V r
  refine ⟨(J15.ordered h sr B lam).imp (fun u => ne_of_lt u),?_⟩
  intro t ht m hm
  by_contra! l
  unfold r at ht
  rw [J15.times h] at ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 ht
  have t : |y.1 - (θ + at0 P Q k cp o i m)| < qAp P Q.s := by
    rw [← at0_eq]; exact l
  have b := bill_hit (List.mem_filter.1 hy).1 t
  exact small.not_ge (b.trans (Finset.single_le_sum (f:=fun m => bill (qAp P Q.s) (at0 P Q k cp o i m) θ ℓ) (fun _ _ => zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm))))

end FH.J16
#print axioms FH.J16.avoid
