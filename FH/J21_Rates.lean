/- The one normal-coordinate gain dominates both the level count
   and the loss in the Test 7 budget. -/
import FH.J21_Cost
import FH.DT_Power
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


lemma ev_count {σ : ℝ} (h : 0 < σ) (P : Params) (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, (levels P d k : ℝ) ≤ d^σ := by
  filter_upwards [DT.ev_levels (σ := 4*σ) (by positivity), eventually_gt_atTop (0:ℝ)] with d x p
  have u := x P.B
  rw [dx,show 4*σ/4=σ by ring,Real.rpow_neg p.le,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul] at u
  refine le_trans ?_ u
  unfold levels lastLevel
  push_cast
  have hs : d/2^k ≤ d := div_le_self p.le (one_le_pow₀ (by norm_num))
  have hj : Nat.log 2 ⌊d / 2^k / (P.B:ℝ)⌋₊ ≤ Nat.log 2 ⌊d / (P.B:ℝ)⌋₊ :=
    Nat.log_mono_right (Nat.floor_mono (div_le_div_of_nonneg_right hs (by positivity)))
  exact add_le_add (Nat.cast_le.mpr hj) le_rfl

lemma ev_small (R : Run A P₀ c) (X : ℝ) (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, X * (levels P₀ d k:ℝ) * d^(P₀.ζ+10*P₀.σ-1) ≤ 1/16 := by
  have h := (J8.exps R).2.2.1
  have p := (R.ok 0).exp.s2
  rw [(R.ok 0).same.ζ,(R.ok 0).same.σ] at p
  filter_upwards [ev_count h P₀ k,DT.ev_power
    (p:= P₀.σ + (P₀.ζ+10*P₀.σ-1)) (q:=0) (by linarith) |X| (show 0 < (1:ℝ)/16 by norm_num),
    eventually_gt_atTop (0:ℝ)] with d l u pos
  rw [Real.rpow_add pos,← mul_assoc,Real.rpow_zero,mul_one] at u
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) l (by positivity) (abs_nonneg _)) (by positivity)) u

lemma side (R : Run A P₀ c) (j k : ℕ) (X : ℝ) :
    ∀ᶠ n in atTop, let Q := Qj (R.D n) j; let S := R.S n
      J12.Exact Q →
      DT.Charge.Rates S.P Q.L1 ∧ Real.exp 1 ≤ threshold S.P Q.L1 ∧
      (S.P.B:ℝ) ≤ Q.s/2^k ∧ X * (levels P₀ Q.s k:ℝ) * Q.s^(P₀.ζ+10*P₀.σ-1) ≤ 1/16 := by
  obtain ⟨N,r⟩ := DT.Charge.rates_uniform P₀ c
  have side := J16.side_growth R j
  filter_upwards [side.eventually (ev_small R X k), side.eventually_ge_atTop (N:ℝ),
    side.eventually_ge_atTop (Real.exp (Real.exp 1)),side.eventually_ge_atTop (P₀.B * (2:ℝ)^k)]
    with n l h u t
  intro Q S s
  change (N:ℝ) ≤ Q.s at h
  change Real.exp (Real.exp 1) ≤ Q.s at u
  rw [← s.s1] at h u
  have a := r Q.L1 (by exact_mod_cast h) _ (R.ok n)
  refine ⟨a,?_,?_,l⟩
  · exact le_trans ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le u)).mpr u) a.ln
  · apply (le_div_iff₀ (by positivity)).mpr
    change (↑(R.S n).P.B:ℝ) * 2^k ≤ _
    rw [(R.ok n).same.B]
    exact t
end FH.J21
#print axioms FH.J21.ev_small
#print axioms FH.J21.side
