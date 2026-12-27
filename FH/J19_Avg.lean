/- The exposed charge averages over the discrete draw only. -/
import FH.J19_Adjacent
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J19
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}

open FH.J18 (fee billG penalty Paid Scope coef scale)
open FH.HX.Cu.J9 (cross)
open FHGR (nx gs gs_cons gaps_sorted)
variable {E H U : ℝ} {y : Ev}

lemma tag_meas (E : ℝ) (tag : FreeEvent → Prop) : Meas (tagged E tag) := by
  intro n
  induction n with
  | zero => intro ev; simp [lst,tagged]
  | succ n ih =>
    intro ev
    have m : Measurable fun t : Fin (n+1) → ℝ => Fin.tail t :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
    have a := (ih (Fin.tail ev)).comp m
    have b : Measurable fun t : Fin (n+1) → ℝ =>
        er (nx (fee E) (t 0) (List.ofFn (Fin.tail t))) := by
      cases n with
      | zero => simp [nx]
      | succ n =>
        simp only [List.ofFn_succ,nx,J18.fee,logp]
        refine ENNReal.measurable_ofReal.comp (measurable_const.max
          (Real.measurable_log.comp (measurable_const.div ?_)))
        exact (measurable_pi_apply (Fin.succ (0 : Fin (n+1)))).sub (measurable_pi_apply 0)
    unfold lst
    simp only [List.ofFn_succ,tagged,List.map_ofFn]
    exact (measurable_const.mul b).add a

lemma total (r : Room Q.s k cp) (o : Site) (ℓ : List Ev) :
    (∑ i, tagged E (J15.near Q k cp o i) ℓ) ≤
      Fintype.card (Draw Q.s k cp) * er (J15.price k cp/Q.s) * er (billG E ℓ) := by
  induction ℓ with
  | nil => simp [tagged,billG,gs]
  | cons y ℓ ih =>
    simp only [tagged,Finset.sum_add_distrib,← Finset.sum_mul,bill_cons,mul_add]
    exact add_le_add (mul_le_mul_right' (J15.hits r o y.2) _) ih

lemma raw (s : Scope P₀ c S Q a b lam C U H) (p : Paid P₀ Q.s) (r : Room Q.s k cp) (o : Site) :
    J12.Cost S b Q lam (fun i _ => tagged (Q.s^(4*S.P.σ)) (J15.near Q k cp o i))
      (er (J15.price k cp/Q.s) * er (8 * coef C (U+2) H * scale a Q)) := by
  let y := (Fintype.card (Draw Q.s k cp):ℝ≥0∞) * er (J15.price k cp/Q.s)
  have hy : y ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top
  refine s.toSample.fixed (p := fun i => tagged (Q.s^(4*S.P.σ)) (J15.near Q k cp o i))
    (fun _ _ _ => le_rfl) ?_
  refine (J11.hist_mono (total r o)).trans ?_
  rw [J11.hist_mul hy]
  exact (mul_le_mul_left' (s.gap p) y).trans_eq (by unfold y; ring)

end FH.J19
#print axioms FH.J19.raw
