/-
FH.HY_Ar: thresholds for the circumference: for `L ≥ L₁` (`L₁` after the constants up to `R₀`, before `ε` and the slope) `J(L) ≥ 1`, `200 R_{J-1} ≤ L`, the field `h_N` lies in the disc of stage `J(L)`, and `A L^n e^{-2^{J(L)}} ≤ 1` (`thrL`).
Uses `1 < ρ`, `ρ^ν < √2`, `4 < Mν` of (G2). No axioms, no `sorry`.
-/
import FH.HX_XZA
import FH.U_C11
open Filter Topology
set_option linter.all false
noncomputable section
namespace FH.HY
open FHG
theorem thrL [FHGR.U.Item3] {F : Fix3} (hF : F.Ok) {q : Par} (hR : 1 ≤ q.R₀) {cs A : ℝ} (hc : 0 < cs) (n : ℕ) : ∃ L1 : ℕ, ∀ L : ℕ, L1 ≤ L → 1 ≤ Jd F q L ∧ 200 * Rj F q (Jd F q L - 1) ≤ L ∧
    FH.HI.hN L ≤ cs / Rj F q (Jd F q L - 1) ^ 10 / 2 ∧ FH.HI.hN L ≤ 1 / 16 ∧ A * (L:ℝ) ^ n * Real.exp (-(2:ℝ) ^ (Jd F q L)) ≤ 1 := by
  have hF' := hF
  obtain ⟨-, -, -, ⟨ν0, ρ1, ρν, Mν, -, -⟩, -⟩ := hF
  set M := F.M
  set ν := F.νt
  set ρ := F.rh
  have M0 : 0 < M := by by_contra h; push_neg at h; nlinarith
  have t1 : Tendsto (fun L : ℕ => (L:ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have tl : Tendsto (fun L : ℕ => Real.log ((L:ℝ) + 2)) atTop atTop := Real.tendsto_log_atTop.comp t1
  have o1 : ∀ r s : ℝ, 0 < s → ∀ C > 0, ∀ᶠ L : ℕ in atTop, Real.log ((L:ℝ) + 2) ^ r ≤ C * ((L:ℝ) + 2) ^ s := fun r s hs C hC => by
    have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hC
    filter_upwards [t1.eventually h, tl.eventually_ge_atTop 0] with L h h0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), Real.norm_of_nonneg (by positivity)] at h; exact h
  set K : ℝ := q.R₀ ^ (2 * ν) with hK
  have K0 : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have e1 : ∀ᶠ L : ℕ in atTop, q.R₀ ≤ Real.log ((L:ℝ) + 2) ^ M := ((tendsto_rpow_atTop M0).comp tl).eventually_ge_atTop _
  have e2 := o1 M 1 one_pos (1 / 400) (by norm_num)
  have e3 := o1 (10 * M) 1 one_pos (cs / 4) (by linarith)
  have e4 : ∀ᶠ L : ℕ in atTop, 256 ≤ (L:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e5 : ∀ᶠ L : ℕ in atTop, K * (n + |A| + 1) + 1 ≤ Real.log ((L:ℝ) + 2) := tl.eventually_ge_atTop _
  obtain ⟨L1, h⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨L1, fun L hL => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h L hL
  rw [Real.rpow_one] at h2 h3
  set x := Real.log ((L:ℝ) + 2) with hx
  have L0 : (0:ℝ) < L := by linarith
  have x1 : 1 ≤ x := by have := abs_nonneg A; have : 0 ≤ K * (n + |A| + 1) := by positivity
                        linarith
  have R0 : 0 < q.R₀ := by linarith
  have xe : Real.log (2 + (L:ℝ)) = x := by rw [add_comm]
  have mem := FHGR.U.Rj_mem hF' R0 (L:ℝ) 
  rw [xe] at mem
  have J1 : 1 ≤ Jd F q L := by
    by_contra h
    have h : Jd F q L = 0 := by omega
    rw [h] at mem; unfold Rj at mem; rw [pow_zero, mul_one] at mem; linarith
  have R1 : Rj F q (Jd F q L - 1) ≤ x ^ M := by
    have := Nat.notMem_of_lt_sInf (show Jd F q L - 1 < sInf {j | Real.log (2 + (L:ℝ)) ^ F.M < Rj F q j} by show _ < Jd F q L; omega)
    rw [Set.mem_setOf_eq, xe] at this; exact not_lt.1 this
  have Rp : 0 < Rj F q (Jd F q L - 1) := by unfold Rj; have : 0 < F.rh := by linarith
                                            positivity
  have h400 : (L:ℝ) + 2 ≤ 2 * L := by linarith
  have N1 : FH.HI.Nn L = (L:ℝ) ^ 2 := by unfold FH.HI.Nn; ring
  have hN1 : FH.HI.hN L ≤ (L:ℝ)⁻¹ := by
    unfold FH.HI.hN; rw [N1, ← Real.rpow_natCast, ← Real.rpow_mul L0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine ⟨J1, ?_, ?_, ?_, ?_⟩
  · linarith
  · refine hN1.trans ?_
    have a : Rj F q (Jd F q L - 1) ^ 10 ≤ x ^ (10 * M) := by
      calc _ ≤ (x ^ M) ^ 10 := pow_le_pow_left₀ Rp.le R1 10
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    have b : Rj F q (Jd F q L - 1) ^ 10 ≤ cs / 2 * L := by nlinarith
    rw [div_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ L0]; linarith
  · refine hN1.trans ?_
    rw [inv_le_comm₀ L0 (by norm_num)]; linarith
  · set J := Jd F q L
    have p1 : x ^ (8:ℕ) / K ≤ (2:ℝ) ^ J := by
      have ρ0 : 0 < ρ := by linarith
      have a1 : x ^ (2 * (M * ν)) ≤ (q.R₀ * ρ ^ J) ^ (2 * ν) := by
        calc _ = (x ^ M) ^ (2 * ν) := by rw [← Real.rpow_mul (by linarith)]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) mem.le (by linarith)
      have a2 : (q.R₀ * ρ ^ J) ^ (2 * ν) ≤ K * 2 ^ J := by
        rw [Real.mul_rpow R0.le (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ K0.le
        calc (ρ ^ J) ^ (2 * ν) = ((ρ ^ ν) ^ 2) ^ J := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ρ0.le, ← Real.rpow_mul ρ0.le, ← Real.rpow_mul ρ0.le]; congr 1; push_cast; ring
          _ ≤ 2 ^ J := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              have := pow_le_pow_left₀ (Real.rpow_nonneg ρ0.le ν) ρν.le 2
              rwa [Real.sq_sqrt (by norm_num)] at this
      have a3 : x ^ (8:ℕ) ≤ x ^ (2 * (M * ν)) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le x1 (by push_cast; linarith)
      rw [div_le_iff₀ K0, mul_comm]; exact a3.trans (a1.trans a2)
    have p2 : (n + |A|) * x ≤ (2:ℝ) ^ J := by
      refine le_trans ?_ p1
      rw [le_div_iff₀ K0]
      have : x ^ 2 ≤ x ^ 8 := pow_le_pow_right₀ x1 (by norm_num)
      have : K * (n + |A|) ≤ x := by have : 0 ≤ K := K0.le
                                     nlinarith
      nlinarith
    have p3 : (L:ℝ) ^ n ≤ Real.exp (n * x) := by
      rw [mul_comm, Real.exp_mul, hx, Real.exp_log (by linarith), Real.rpow_natCast]
      exact pow_le_pow_left₀ L0.le (by linarith) _
    have p4 : A ≤ Real.exp (|A| * x) := by
      have := Real.add_one_le_exp (|A| * x)
      have : |A| ≤ |A| * x := le_mul_of_one_le_right (abs_nonneg _) x1
      linarith [le_abs_self A]
    calc _ ≤ Real.exp (|A| * x) * Real.exp (n * x) * Real.exp (-(2:ℝ) ^ J) := by gcongr
      _ = Real.exp ((n + |A|) * x - 2 ^ J) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
end FH.HY
#print axioms FH.HY.thrL
