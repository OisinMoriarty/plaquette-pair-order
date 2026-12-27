/- Normalize the gap charge by the allowance in Test 4. -/
import FH.J19_Avg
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


def budget (P : Params) (a d : ℝ) := d^P.σ * (a^2*d^3)/d

def test (P : Params) (Q : Box) (a : ℝ) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (_ : ℝ) (ℓ : List Ev) :=
  er (1/budget P a Q.s) * tagged (Q.s^(4*P.σ)) (J15.near Q k cp o i) ℓ

lemma test_meas (P : Params) (Q : Box) (a : ℝ) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (t : ℝ) : Meas (test P Q a k cp o i t) :=
  fun n ev => measurable_const.mul (tag_meas _ _ n ev)

lemma test_low (h : 0 < Q.s) (ha : 0 < a) (hk : 5 ≤ k) {i : Draw Q.s k cp}
    (t : test P Q a k cp o i θ ℓ < 1) (lam : Record)
    (s : Srt ℓ) (m : Moves Q ℓ) :
    J16.Gap P a Q.s (J10.read (coreBox (plot Q k cp o i θ) k hk) lam ℓ) := by
  let B := coreBox (plot Q k cp o i θ) k hk
  let E := Q.s^(4*P.σ)
  have u : 0 < budget P a Q.s := by unfold budget; positivity
  have l := mul_le_mul_left' (tally (E := E) (J15.near Q k cp o i)
    (B := B) (fun _ _ h => J15.crossing hk h) s) (er (1/budget P a Q.s))
  have r := lt_of_le_of_lt l t
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one, div_mul_eq_mul_div,
    div_lt_iff₀ u, one_mul, one_mul] at r
  unfold J16.Gap
  rw [gaps_sorted (J15.ordered m s _ _),J15.times m]
  exact r.le

def rate (C U H : ℝ) (k cp : ℕ) := J15.price k cp * (8 * coef C (U+2) H)

lemma test_cost (s : Scope P₀ c S Q a b lam C U H) (p : Paid P₀ Q.s)
    (r : Room Q.s k cp) (o : Site) :
    J12.Cost S b Q lam (test S.P Q a k cp o)
      (er (rate C U H k cp/Q.s^P₀.σ)) := by
  have d := r.1
  have z : 0 ≤ J15.price k cp := by unfold J15.price; positivity
  have ap := s.ap
  have u : 0 < budget S.P a Q.s := by unfold budget; positivity
  have w := (raw s p r o).mul (er (1/budget S.P a Q.s)) ENNReal.ofReal_ne_top
  unfold test
  convert w using 1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ J15.price k cp/Q.s),
    ← ENNReal.ofReal_mul (by positivity),budget,scale,s.toSample.vol,s.ok.same.σ]
  congr 1
  unfold J19.rate
  field_simp

end FH.J19
#print axioms FH.J19.test_cost
