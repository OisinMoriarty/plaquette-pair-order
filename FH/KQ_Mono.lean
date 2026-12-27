/-
FH.KQ_Mono: **`q_j ≤ q_{j+1}`** (Lemma D.16(i), v27 l. 3392: "cut a box of side `d_j` into eight of side `d_{j+1}`"), proved for every run whose potential is admissible (Theorem C.11, (A1)) and every strip `str ≥ 0`.
`run_side`: the numbers of a state along a run. No axioms, no `sorry`.
-/
import FH.KQ_Axis
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH FH.T.U
variable {A : PriorPreds} {P₀ : Params} {c : DConst}
theorem st_nu {S : State} (h : StateOk P₀ c S) : |S.P.ν| ≤ 6 := by
  have := h.d1.nu; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
theorem n3_sq (z : V3_D) : n3 z ^ 2 = V3_D.sq z := by
  unfold n3 V3_D.sq; exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
theorem n3_smul {a : ℝ} (ha : 0 ≤ a) (z : V3_D) : n3 (a • z) = a * n3 z := by
  unfold n3
  rw [show ∑ i, (a • z) i ^ 2 = a ^ 2 * ∑ i, z i ^ 2 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
/-- sides `d_j = b₀ M_j`, `M_j = ⌊2^{-j}R/b₀⌋` -/
theorem dIdx_half (R : ℝ) (j : ℕ) : dIdx R j = 2 * dIdx R (j + 1) + dIdx R j % 2 := by
  have h : dIdx R (j + 1) = dIdx R j / 2 := by
    unfold dIdx
    set x := R / 2 ^ j / b₀ with hx
    rw [show R / 2 ^ (j + 1) / b₀ = x / 2 by rw [hx, pow_succ]; ring]
    rcases le_or_gt x 0 with h0 | h0
    · rw [Nat.floor_of_nonpos h0, Nat.floor_of_nonpos (by linarith)]
    · have a := Nat.floor_le h0.le
      have b := Nat.lt_floor_add_one x
      set m := ⌊x⌋₊
      rw [Nat.floor_eq_iff (by linarith)]
      have e1 : (m / 2) * 2 ≤ m := Nat.div_mul_le_self m 2
      have e2 : m + 1 ≤ (m / 2 + 1) * 2 := by omega
      have e1' : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast e1
      have e2' : (m : ℝ) + 1 ≤ (((m / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast e2
      constructor <;> linarith
  rw [h]; omega
/-- the constant of the errors in `cube_div` -/
def Ec (τ cμ Mp q : ℝ) : ℝ := (16 + 2112 * τ) * 6 + (Kb τ cμ + Mp + q) * (3 * b₀)
theorem mono_j (R : Run A P₀ c) (h0 : 0 ≤ c.str) (hpot : ∀ n, ∃ Φ, Sup (R.S n) Φ) {j : ℕ} {z : V3_D} {v v' : ℝ} (h1 : QjLim R j z v) (h2 : QjLim R (j + 1) z v') : v ≤ v' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have E := (R.ok 0).exp
  have g1 : P₀.γ < 1 / 2 := by rw [← (R.ok 0).same.γ]; exact E.γhalf
  have g0 : 0 < P₀.γ := by rw [← (R.ok 0).same.γ]; exact E.θpos.trans E.θγ
  set K := (16 + 2112 * P₀.τ) * 9 + (Kb P₀.τ c.cμ + c.Mp + (|v'| + ε)) * (3 * (b₀ : ℝ)) with hK
  obtain ⟨n, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((h1 (ε / 4) (by linarith)).and (h2 (ε / 4) (by linarith))).and (R.top.eventually (side_ev (K := K) (e := ε / 4) g1 (by linarith) j z g0))).and
    (R.top.eventually (side_ev (K := K) (e := ε / 4) g1 (by linarith) (j + 1) z g0)) |>.exists
  obtain ⟨Φ, hΦ⟩ := hpot n
  have hS := R.ok n
  have hγ := hS.same.γ
  have hτ := hS.same.τ
  obtain ⟨d1, m1, -, s1, s2⟩ := k3
  obtain ⟨-, m2, -⟩ := k4
  set D := R.D n
  set M := dIdx D j
  set M' := dIdx D (j + 1)
  have ha : aR (R.S n).P D = D ^ (-P₀.γ) := by unfold aR; rw [hγ]
  dsimp only at k1 k2
  rw [ha] at k1 k2
  set a := D ^ (-P₀.γ) with haa
  have a0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have a1 : a ≤ 1 := by rw [haa, Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow d1 g0.le)
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le a1
  change ((_ : ℝ) : EReal) ≤ openSup _ _ (cubeBox M) _ ∧ _ at k1
  change _ ∧ openSup _ _ (cubeBox M') _ ≤ ((_ : ℝ) : EReal) at k2
  have u1 := k1.1; have u2 := k2.2
  rw [show (Qj D j).vol = ((b₀ : ℝ) * M) ^ 3 from cb_vol m1] at u1
  rw [show (Qj D (j + 1)).vol = ((b₀ : ℝ) * M') ^ 3 from cb_vol m2] at u2
  have key := cube_div hΦ hS.mu (st_nu hS) (b := a • z) s2 h0 (dIdx_half D j) (by norm_num) m2 (p := (R.S n).P.p) (A := a ^ 2 * (v' + ε / 4)) fun B hB => by
    refine (cube_tr hS.pot m2 hB u2).trans (EReal.coe_le_coe_iff.2 (le_of_eq (by ring)))
  have fin := EReal.coe_le_coe_iff.1 (u1.trans key)
  rw [hτ] at fin
  set N : ℝ := (b₀ : ℝ) * M
  have N0 : 0 < N := by have : (0 : ℝ) < b₀ := by norm_num [b₀]
                        have : (0 : ℝ) < M := by exact_mod_cast m1
                        positivity
  have r1 : ((M % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : M % 2 ≤ 1)
  have r0 : (0 : ℝ) ≤ ((M % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have t0 := P₀.hτ
  have cA : |a ^ 2 * (v' + ε / 4)| ≤ |v'| + ε := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    refine (mul_le_of_le_one_left (abs_nonneg _) a2).trans ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (show 0 < ε / 4 by linarith)]; linarith
  have kb : 0 ≤ Kb P₀.τ c.cμ := by unfold Kb; positivity
  have e1 : (Kb P₀.τ c.cμ + |(R.S n).P.p| + |a ^ 2 * (v' + ε / 4)|) * (3 * ((b₀ : ℝ) * ((M % 2 : ℕ) : ℝ))) ≤ (Kb P₀.τ c.cμ + c.Mp + (|v'| + ε)) * (3 * (b₀ : ℝ)) := by
    have := hS.pr
    refine mul_le_mul (by linarith) (by nlinarith) (by positivity) ?_
    have := abs_nonneg (R.S n).P.p; have := abs_nonneg v'; linarith
  have e2 : ((16 + 2112 * P₀.τ) * (3 * (((2 : ℕ) : ℝ) + 1)) + (Kb P₀.τ c.cμ + |(R.S n).P.p| + |a ^ 2 * (v' + ε / 4)|) * (3 * ((b₀ : ℝ) * ((M % 2 : ℕ) : ℝ)))) * N ^ 2 ≤ K * N ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hK]; push_cast; linarith
  have p : 0 < a ^ 2 * N ^ 3 := by positivity
  have fin2 : a ^ 2 * N ^ 3 * v ≤ a ^ 2 * N ^ 3 * (v' + ε) := by nlinarith
  exact le_of_mul_le_mul_left fin2 p
end FH.KQ
#print axioms FH.KQ.mono_j
