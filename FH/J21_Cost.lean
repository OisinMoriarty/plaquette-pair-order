/- Normalize the crowded-cell charge by the actual Test 7 allowance. -/
import FH.J21_Excess
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT FH.J20
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)

variable {T : Tile} {e : Ev}

open FH.J14 (Sample)

open FH.J12 (plot)

def budget (P : Params) (a d : ℝ) := d^(-10*P.σ) * (a^2*d^3)

def factor (P : Params) (a d : ℝ) (k : ℕ) :=
  (3*d^P.ζ * number P d k)/budget P a d

def test (P : Params) (Q : Box) (a : ℝ) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (_ : ℝ) (ℓ : List Ev) :=
  er (factor P a Q.s k) * offered P Q k cp o i ℓ

lemma test_meas (P : Params) (Q : Box) (a : ℝ) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (t : ℝ) : Meas (test P Q a k cp o i t) :=
  fun n ev => measurable_const.mul (offered_meas _ _ _ _ _ _ n ev)

lemma test_low {i : Draw Q.s k cp} (s : Sample P₀ c S Q a b lam C)
    (big : (S.P.B:ℝ) ≤ Q.s/2^k) (reg : Valid Q.L1 ℓ)
    (hr : Real.exp 1 ≤ threshold S.P Q.L1) (hk : 5 ≤ k)
    (t : test S.P Q a k cp o i θ ℓ < 1) :
    let V := plot Q k cp o i θ
    seven S.P V k (J10.read (coreBox V k hk) lam ℓ) ≤ budget S.P a Q.s := by
  intro V
  have h := Q.hlen.trans_eq s.cube.s3
  have ha := s.ap
  have u : 0 < budget S.P a Q.s := by unfold budget; positivity
  have l := mul_le_mul_left' (seen_le reg hr o i) (er (factor S.P a Q.s k))
  have r := lt_of_le_of_lt l t
  rw [factor, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one, div_mul_eq_mul_div,
    div_lt_iff₀ u, one_mul, mul_assoc] at r
  exact (seven_le reg s.cube (grid s big o i θ) hk ((Real.exp_pos _).le.trans hr) lam).trans r.le


def rate (C U H : ℝ) (k cp : ℕ) :=
  3 * (J15.mult k:ℝ) * (2*J15.price k cp) * (16*coef C (U+10) H)

lemma test_cost (s : Scope P₀ c S Q a b lam C U H)
    (h : DT.Charge.Rates S.P Q.L1) (r : Room Q.s k cp) (o : Site) :
    J12.Cost S b Q lam (test S.P Q a k cp o)
      (er (J21.rate C U H k cp * (levels P₀ Q.s k:ℝ) * Q.s^(P₀.ζ+10*P₀.σ-1))) := by
  have d := r.1
  have z : 0 ≤ J15.price k cp := by unfold J15.price; positivity
  have ap := s.ap
  have u : 0 < budget S.P a Q.s := by unfold budget; positivity
  have w := (J20.avg s h r o).mul (er (factor S.P a Q.s k)) ENNReal.ofReal_ne_top
  unfold test
  convert w using 1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*J15.price k cp/Q.s),
    factor, ← ENNReal.ofReal_mul (by positivity),budget,scale,s.toSample.vol,s.ok.same.σ,
    s.ok.same.ζ,number,show levels S.P Q.s k = levels P₀ Q.s k by unfold levels;rw [s.ok.same.B],
    Nat.cast_mul,Real.rpow_sub d,Real.rpow_add d,Real.rpow_one,neg_mul,Real.rpow_neg d.le]
  congr 1
  unfold J21.rate
  field_simp

end FH.J21
#print axioms FH.J21.test_low
#print axioms FH.J21.test_cost
