/-
FH.DT_Tail. Exponential comparison of restricted torus laws under a family
of tilts. The low-projection tail and the six coordinate tails in D.10.2
are estimated together, with the same constant at every amplitude.
-/
import FH.DT_D11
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
section
variable {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ}

theorem shift_wT {w : Word} {n : ℕ} {ev : Fin n → FreeEvent} {ts : Fin n → ℝ}
    {b d : V3_D} {C : ℝ} (h : dot3_D b (curT P m (tH w ts ev)) ≤ dot3_D d (curT P m (tH w ts ev)) + C) :
    wT P Φ m b w ev ts ≤ er (Real.exp C) * wT P Φ m d w ev ts := by
  unfold wT
  rw [KQ.cur_eq]
  split
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have t0 : 0 ≤ (P.τ / 2) ^ n := pow_nonneg (by linarith [P.hτ]) _
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) t0
    unfold dot3_D at h
    linarith
  · simp

theorem shift_many {ι : Type} [Fintype ι] (ms : MeasT Φ m) {b : V3_D} (d : ι → V3_D) (C : ι → ℝ)
    {E : THist → Prop} (h : ∀ x, E x → ∃ i, dot3_D b (curT P m x) ≤ dot3_D (d i) (curT P m x) + C i) :
    ZperF P Φ m b (FH.ind E) ≤ ∑ i, er (Real.exp (C i)) * Zper P Φ m (d i) := by
  simp only [← ZperF_one,zperF_eq,mul_one]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  have meas := fun i => wT_meas (P := P) ms (d i) (w0 m w) ev
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finset_sum _ fun i _ => (meas i).const_mul _]
  refine lintegral_mono fun ts => ?_
  by_cases e : E (tH (w0 m w) ts ev)
  · rw [FH.ind,if_pos e,mul_one]
    obtain ⟨i,hi⟩ := h _ e
    exact (shift_wT hi).trans (Finset.single_le_sum (f := fun k => er (Real.exp (C k)) * wT P Φ m (d k) (w0 m w) ev ts) (fun _ _ => zero_le _) (Finset.mem_univ i))
  · rw [FH.ind,if_neg e,mul_zero]; exact zero_le _
end

abbrev Axis := Fin 3 × Bool
abbrev Probe := Option Axis
def dir (k : Axis) : V3_D := Pi.single k.1 (if k.2 then 1 else -1)
def tilt (u : V3_D) (r : ℝ) : Probe → V3_D
  | none => 0
  | some k => r • (u + dir k)
def toll (cp C' M T : ℝ) : Probe → ℝ
  | none => cp / 2 * M ^ 2 * T
  | some _ => -(C' / 2 * M ^ 2 * T)

theorem dir_sq (k : Axis) : V3_D.sq (dir k) = 1 := by
  unfold V3_D.sq
  rw [Finset.sum_eq_single k.1]
  · simp [dir]
  · exact fun i _ h => by simp [dir,Pi.single_eq_of_ne h]
  · simp

theorem dir_dot (k : Axis) (v : V3_D) :
    dot3_D (dir k) v = (if k.2 then 1 else -1) * v k.1 := by
  unfold dot3_D
  rw [Finset.sum_eq_single k.1]
  · simp [dir]
  · exact fun i _ h => by simp [dir,Pi.single_eq_of_ne h]
  · simp

theorem dir_large {v : V3_D} {c : ℝ} (c0 : 0 ≤ c) (h : ¬ Real.sqrt (V3_D.sq v) ≤ c) :
    ∃ k : Axis, c / 2 ≤ dot3_D (dir k) v := by
  by_contra h'
  push_neg at h'
  have a : ∀ i, v i ^ 2 ≤ (c / 2) ^ 2 := by
    intro i
    have h1 := h' (i,true); have h2 := h' (i,false)
    rw [dir_dot] at h1 h2; simp at h1 h2
    nlinarith
  refine h (Real.sqrt_le_iff.2 ⟨c0,?_⟩)
  rw [V3_D.sq, Fin.sum_univ_three]
  nlinarith [a 0,a 1,a 2]

theorem add_sq {u v : V3_D} (hu : V3_D.sq u = 1) (hv : V3_D.sq v = 1) :
    V3_D.sq (u + v) ≤ 4 := by
  calc
    _ ≤ ∑ i, (2 * u i ^ 2 + 2 * v i ^ 2) := Finset.sum_le_sum fun i _ => by
      rw [Pi.add_apply]
      nlinarith [sq_nonneg (u i - v i)]
    _ = 4 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      unfold V3_D.sq at hu hv
      linarith

theorem tilt_sq {u : V3_D} (hu : V3_D.sq u = 1) (r : ℝ) (i : Probe) :
    V3_D.sq (tilt u r i) ≤ 4 * r ^ 2 := by
  cases i with
  | none => simp [tilt,V3_D.sq]; positivity
  | some k =>
    rw [tilt,sq_smul,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (add_sq hu (dir_sq k)) (sq_nonneg r)

theorem vel_scale {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) (P : Params) (u : V3_D) (M : ℝ) (h : THist) :
    dot3_D ((a * M) • u) (curT P m h) = M * (a ^ 2 * (m : ℝ) ^ 3) * dot3_D u (velT P a m h) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold dot3_D velT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp

theorem probe_tail {m : ℕ} (hm : 0 < m) {a M C' : ℝ} (ha : 0 < a) (hM : 0 < M) (hc : 0 ≤ C')
    {P : Params} {cp : ℝ} {u : V3_D} {h : THist} (bad : ¬ Ev10 P cp C' M a m u h) :
    ∃ i, dot3_D ((a * M) • u) (curT P m h) ≤ dot3_D (tilt u (a * M) i) (curT P m h) +
      toll cp C' M (a ^ 2 * (m : ℝ) ^ 3) i := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set T := a ^ 2 * (m : ℝ) ^ 3
  have mt : 0 ≤ M * T := by unfold T; positivity
  by_cases h0 : cp * M / 2 ≤ dot3_D u (velT P a m h)
  · obtain ⟨k,hk⟩ := dir_large (mul_nonneg hc hM.le) (fun h' => bad ⟨h0,h'⟩)
    refine ⟨some k,?_⟩
    rw [tilt,toll,vel_scale hm ha,vel_scale hm ha]
    have eq : dot3_D (u + dir k) (velT P a m h) = dot3_D u (velT P a m h) + dot3_D (dir k) (velT P a m h) := by
      unfold dot3_D; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left hk mt]
  · refine ⟨none,?_⟩
    rw [tilt,toll,vel_scale hm ha,show dot3_D 0 (curT P m h) = 0 by simp [dot3_D]]
    linarith [mul_le_mul_of_nonneg_left (not_le.1 h0).le mt]

set_option maxHeartbeats 500000 in
theorem untilt_good {m : ℕ} (hm : 0 < m) {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    {P : Params} {cp C' : ℝ} {u : V3_D} (hu : V3_D.sq u = 1)
    (Φ : ℕ → History → ℝ) (E : THist → Prop) :
    er (Real.exp (-(C' * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)))) *
      ZperF P Φ m ((a * M) • u) (FH.ind fun h => E h ∧ Ev10 P cp C' M a m u h) ≤
      ZperF P Φ m 0 (FH.ind fun h => E h ∧ Ev10 P cp C' M a m u h) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have c := untilt (P := P) (Ψ := Φ) (m := m) ((a * M) • u)
      (E := fun h => E h ∧ Ev10 P cp C' M a m u h) (C := C' * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3))
      fun x hx => by
    have h := dot_le u (velT P a m x)
    rw [hu,Real.sqrt_one,one_mul] at h
    have d := (le_abs_self _).trans (h.trans hx.2.2)
    rw [vel_scale hm ha]
    exact (mul_le_mul_of_nonneg_left d (show 0 ≤ M * (a ^ 2 * (m : ℝ) ^ 3) by positivity)).trans_eq (by ring)
  refine (mul_le_mul_left' c (er (Real.exp (-(C' * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)))))).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]

end FH.DT
#print axioms FH.DT.untilt_good
#print axioms FH.DT.probe_tail
#print axioms FH.DT.shift_many

