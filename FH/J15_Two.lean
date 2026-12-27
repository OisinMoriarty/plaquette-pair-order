/- Test 2 and the cardinality cap in Pass share one Markov estimate. -/
import FH.J15_Last
import FH.J15_Count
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

def inc (P : Params) (Q : Box) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (_ : ℝ) (ℓ : List Ev) :=
  er (mult k / allowance P Q.s) * tickets Q k cp o i ℓ

lemma inc_meas (P : Params) (Q : Box) (k cp : ℕ) (o : Site)
    (i : Draw Q.s k cp) (t : ℝ) : Meas (inc P Q k cp o i t) := by
  intro n ev
  simp only [inc,tickets,lst,List.map_ofFn,Function.comp_def]
  exact measurable_const

lemma inc_lt (h : 0 < Q.s) (hk : 5 ≤ k) {i : Draw Q.s k cp}
    (t : inc P Q k cp o i θ ℓ < 1) :
    let V := plot Q k cp o i θ
    let B := coreBox V k hk
    (mult k:ℝ) * (hv B ℓ).length ≤ allowance P V.s := by
  let V := plot Q k cp o i θ
  let B := coreBox V k hk
  have m := mul_le_mul_left' (charges Q hk cp o i θ ℓ) (er (mult k/allowance P Q.s))
  have p : 0 < allowance P Q.s := by unfold allowance;positivity
  have z := lt_of_le_of_lt m t
  rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_lt_one,div_mul_eq_mul_div,
    div_lt_iff₀ p,one_mul] at z
  exact z.le

lemma low (h : 0 < Q.s) (hk : 5 ≤ k) {i : Draw Q.s k cp}
    (e : (plot Q k cp o i θ).OnLattice)
    (t : inc P Q k cp o i θ ℓ < 1) (lam : Record) :
    let V := plot Q k cp o i θ
    let B := coreBox V k hk
    (hv B ℓ).length ≤ allowance P V.s ∧
    ((∑ p ∈ finalTiles P V k, KP p.1 (J10.read B lam ℓ) p.2:ℕ):ℝ) ≤ allowance P V.s := by
  intro V B
  have m := inc_lt h hk t
  refine ⟨le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast mult_one k : (1:ℝ) ≤ mult k)) m,le_trans ?_ m⟩
  exact_mod_cast kp e P k (J10.read B lam ℓ)

def coeff (P₀ : Params) (c : DConst) (C : ℝ) (k cp : ℕ) :=
  (mult k:ℝ)*price k cp*2*J14.rate P₀ c C

lemma inc_cost (h : Sample P₀ c S Q a b lam C) (rm : Room Q.s k cp) (o : Site) :
    J12.Cost S b Q lam (inc S.P Q k cp o)
      (er (coeff P₀ c C k cp / Q.s^(3*P₀.σ))) := by
  have hp := rm.1
  have rate := zero_le_one.trans (J14.rate_low P₀ c C)
  have u : 0 ≤ price k cp := by unfold price;positivity
  have al : 0 < allowance S.P Q.s := by unfold allowance;positivity
  have e := (estimates rm h o).mul (er (mult k / allowance S.P Q.s)) ENNReal.ofReal_ne_top
  unfold inc
  convert e using 1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ price k cp / Q.s),
      ← ENNReal.ofReal_mul (by positivity),allowance,Real.rpow_add hp,Real.rpow_two,
      h.ok.same.σ]
  congr 1
  unfold coeff
  field_simp

end FH.J15
#print axioms FH.J15.low
#print axioms FH.J15.inc_cost
