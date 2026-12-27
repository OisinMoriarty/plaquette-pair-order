/-
Exponential budgets on the actual torus. Arbitrary measurable tests can be combined by finite covers with an explicit entropy charge.
-/
import FH.DT_Snapshots
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

def fee (P : Params) (m i : ℕ) := reserve P m (Nat.log 2 m - i)
theorem size_one (i : ℕ) : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
theorem size_le (hi : i ≤ Nat.log 2 m) : (2:ℕ)^i ≤ m :=
  (Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self 2 (NeZero.ne m))

theorem fee_volume (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) :
    (m:ℝ)^3 ≤ 2 * (2:ℝ)^i * fee P m i := by
  have b : (m:ℝ) < 2*(2:ℝ)^Nat.log 2 m := by
    rw [mul_comm,← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have u : 1 ≤ rj m (Nat.log 2 m - i) := by
    rw [rj,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast size_le (Nat.sub_le (Nat.log 2 m) i)
  have d := Real.one_le_rpow u hσ.le
  unfold fee reserve
  rw [← mul_assoc, mul_assoc 2,← pow_add, Nat.add_sub_of_le hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg (m:ℝ)) d)
    (show 0 ≤ 2*(2:ℝ)^Nat.log 2 m by positivity))
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_right b.le (by positivity)

theorem fee_side (hσ : 0 < P.σ) (i : ℕ) : (m:ℝ) ≤ fee P m i := by
  have u : 1 ≤ rj m (Nat.log 2 m - i) := by
    rw [rj,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast size_le (Nat.sub_le (Nat.log 2 m) i)
  have o : (1:ℝ) ≤ m := by exact_mod_cast NeZero.one_le (n:=m)
  have d := Real.one_le_rpow u hσ.le
  exact le_trans (by simpa [pow_two] using mul_le_mul_of_nonneg_left o (Nat.cast_nonneg (α:=ℝ) m))
    (le_trans (le_mul_of_one_le_right (sq_nonneg (m:ℝ)) d)
      (le_mul_of_one_le_left (by positivity) (size_one _)))

theorem fee_pos (hσ : 0 < P.σ) (i : ℕ) : 0 < fee P m i :=
  lt_of_lt_of_le (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))) (fee_side hσ i)

def Entropy (P : Params) (m i : ℕ) (D : ℝ) (α : Type) [Fintype α] : Prop :=
  (Fintype.card α:ℝ) ≤ Real.exp (D*fee P m i)

theorem Entropy.product [Fintype α] [Fintype β]
    (u : Entropy P m i D α) (v : Entropy P m i E β) : Entropy P m i (D+E) (α × β) := by
  rw [Entropy,Fintype.card_prod,Nat.cast_mul,add_mul,Real.exp_add]
  exact mul_le_mul u v (by positivity) (Real.exp_pos _).le

theorem entropy_bound [Fintype α] (h : (Fintype.card α:ℝ) ≤ D*fee P m i) : Entropy P m i D α := by
  exact h.trans (by linarith [Real.add_one_le_exp (D*fee P m i)])

def Budget (P : Params) (Φ : ℕ → History → ℝ) (m i : ℕ) (C : ℝ) (Y : THist → ℝ) : Prop :=
  ZperF P Φ m 0 (fun h => er (Real.exp (Y h))) ≤ er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i))

theorem Budget.mono {X Y : THist → ℝ} (a : Budget P Φ m i C X) (g : ∀ h, Y h ≤ X h) :
    Budget P Φ m i C Y :=
  (zf_mono (fun h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (g h)))).trans a

theorem cover (ms : MeasT Φ m) [Fintype α] (b : Entropy P m i D α)
    {X : THist → ℝ} {Y : α → THist → ℝ} (me : ∀ v, Seen (Y v))
    (a : ∀ v, Budget P Φ m i C (Y v)) (u : ∀ h, ∃ v, X h ≤ Y v h) :
    Budget P Φ m i (C+D) X := by
  let Z := fun v h => er (Real.exp (Y v h))
  unfold Budget
  refine le_trans (b:=ZperF P Φ m 0 (fun h => ∑ v, Z v h)) (zf_mono ?_) ?_
  · intro h
    obtain ⟨v,hv⟩ := u h
    exact le_trans (b:=Z v h) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hv))
      (Finset.single_le_sum (f:=fun v => Z v h) (fun _ _ => zero_le _) (Finset.mem_univ v))
  rw [zf_sum ms _ Z (fun v _ => ((me v).use (fun x => er (Real.exp x))).out)]
  refine (Finset.sum_le_sum (fun v _ => a v)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Budget.moment {Y : THist → ℝ} (hσ : 0 < P.σ) (u : Seen Y) (p : ∀ h, 0 ≤ Y h)
    (hD : 0 < D) (b : Budget P Φ m i C (fun h => 2*(Y h/D))) (x : D ≤ E) (y : C ≤ E) :
    Moment0 P Φ m E i Y := by
  refine ⟨(u.use er).out,?_⟩
  refine le_trans (b:=er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i))) ?_ ?_
  · apply b.mono
    exact fun h => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (p h) hD x) (by norm_num)
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add_left
      (mul_le_mul_of_nonneg_right y (fee_pos hσ i).le) _))
end Net
end FH.DT
#print axioms FH.DT.Net.cover
#print axioms FH.DT.Net.Budget.moment

