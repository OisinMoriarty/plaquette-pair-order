/-
FH.W13L_Scalars. The threshold: `Scalars` follows from the scalar stages, with the allowances of B86D. The threshold
is chosen after the constants, the starting allowance and the power, before the model.
(Copy of FH.W13_Scalars for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Stages
import FH.B86T_Prefix
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R6 FH.R6.CN FH.BR FH.B
open FH.B86A (liftA lifted fee need)
open FH.B86T (Large jetC budget)

variable {c : Cst} {R₀ : ℝ}

/-- decay of the powers in terms of the reserve -/
theorem exp_dec {h : ℕ → ℝ} (hd : ∀ j, c.Rj R₀ j ^ c.ν ≤ (c.lam R₀ j - h j) * 2^j) (j : ℕ) :
    Real.exp (-((c.lam R₀ j - h j)*2^j)) ≤ Real.exp (-(c.Rj R₀ j ^ c.ν)) :=
  Real.exp_le_exp.2 (neg_le_neg (hd j))

theorem pow_small (hc : c.Ok) (K : ℝ) (hK : 0 ≤ K) (p : ℕ) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∀ n, ∑ j ∈ Finset.range n, K * c.Rj R₀ j ^ p * Real.exp (-(c.Rj R₀ j ^ c.ν)) ≤ 1 := by
  have hr : 1 < c.ϱ := by linarith [hc.r.1]
  have hv := hc.n.1
  have h1 := FH.B86T.large K (p:ℝ) hv
  have h2 : Tendsto (fun R : ℝ => Real.exp (-(R^c.ν)/2) * FH.B86T.budget c.ϱ) atTop (𝓝 0) := by
    have t := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hv).atTop_div_const (by norm_num : (0:ℝ) < 2))).mul_const (FH.B86T.budget c.ϱ)
    simpa [Function.comp_def, neg_div] using t
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h1.and (h2.eventually (gt_mem_nhds zero_lt_one)))
  refine ⟨max 1 a, le_max_left _ _, fun R₀ hR n => ?_⟩
  obtain ⟨hL,hb⟩ := ha R₀ ((le_max_right _ _).trans hR)
  have hs := FH.B86T.series hK hv hr hL 0
  refine le_trans ?_ ((hs.1.sum_le_tsum (Finset.range n) fun j _ => FH.B86T.term_nn hK hL.1 hr 0 j).trans (hs.2.trans hb.le))
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  unfold FH.B86T.term Cst.Rj
  rw [if_pos (Nat.zero_le _), Real.rpow_natCast]

set_option maxHeartbeats 1200000 in
/-- **`Scalars` from the scalar stages** -/
theorem scalars (hc : c.Ok) (D : ℕ) (B C₅ : ℝ) (hB : 0 ≤ B) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∃ h : ℕ → ℝ, h 0 = B ∧ ∀ {M : PM} (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ)
      (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (F : Fam M 0) (N : ℕ),
      Mod6 M mG Ki ok 0 agree c C₅ R₀ → OkC ok →
      (∀ j < N, StartS mG ok agree c R₀ j (stage c R₀ F j).1 (stage c R₀ F j).2) →
      Scalars mG Ki ok agree c C₅ R₀ D h F N := by
  have cv := hc.v
  have fC : 0 ≤ feeC c := by unfold feeC; positivity
  obtain ⟨r,hr,H⟩ := FH.B86D.reserve c hc (D+1) B hB
  obtain ⟨t,_,T⟩ := FH.R6.CN.thr c C₅ hc
  obtain ⟨a1,_,A1⟩ := pow_small hc (feeC c) fC (D+12)
  obtain ⟨a2,_,A2⟩ := pow_small hc (729*c.Cv) (by positivity) (D+3)
  refine ⟨max (max r (feeC c)) (max t (max a1 a2)), le_max_of_le_left (le_max_of_le_left hr), fun R₀ hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := hR
  obtain ⟨h,h0,mono,hn,hp,hd⟩ := H R₀ h1
  have hd' : ∀ j, c.Rj R₀ j ^ c.ν ≤ (c.lam R₀ j - h j) * 2^j := fun j =>
    (div_le_iff₀ (by positivity : (0:ℝ) < 2^j)).mp (by linarith [hd j])
  have one := hr.trans h1
  have R1 := fun j => FH.R6.Rj1 hc one j
  refine ⟨h,h0,fun mG Ki ok agree F N hM hk st => ⟨hM,hc,(T R₀ h3).1,hk,st,hd',
    fun j hj => FH.B86A.siteBound _ (st j hj).B,?_,hn,?_,?_⟩⟩
  · intro j hj
    have hC := h2.trans (FH.R6.Rj_ge0 hc one j)
    have hpow := hp j
    have hsmall := (pow_le_pow_right₀ (R1 j) (Nat.le_succ D)).trans hpow
    have big : c.Rj R₀ j ^ (D+1) ≤ Real.exp ((h (j+1)-h j)*((2^j : ℕ):ℝ)) := by simpa using hpow
    have h4 := hc.pos.2.2.2.2
    have Hfee : fee c R₀ (feeC c) D j (h j) ≤ c.eps R₀ j * Real.exp (h (j+1)*((2^j : ℕ):ℝ)) := by
      have u := FH.B86A.residual (l := c.lam R₀ j) (by linarith : 0 ≤ c.C4) le_rfl (R1 j) big
      unfold fee Cst.eps
      push_cast at u ⊢
      apply le_trans _ u
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [show D+1+12 = D+12+1 by omega, pow_succ _ (D+12)]
      have hmul := mul_le_mul_of_nonneg_right
        (hC.trans (le_mul_of_one_le_left (by linarith [R1 j] : 0 ≤ c.Rj R₀ j) h4))
        (by have := R1 j; positivity : 0 ≤ c.Rj R₀ j ^ (D+12))
      linarith only [hmul]
    exact FH.B86A.step _ _ _ _ _ _ _ _ _ _ (fun a => ((st j hj).lab a).1.A0) (fun a => ((st j hj).lab a).2.1)
      (R1 j) (mono (Nat.le_succ j)) (by simpa using hsmall) (hn _) _
      (by have := R1 j; unfold fee; positivity) Hfee
  · intro n
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (A2 R₀ h5 n)
    have := R1 j
    exact mul_le_mul_of_nonneg_left (exp_dec hd' j) (by positivity)
  · intro j
    have := R1 j
    refine le_trans (mul_le_mul_of_nonneg_left (exp_dec hd' j) (by positivity)) ?_
    refine le_trans ?_ (A1 R₀ h4 (j+1))
    exact Finset.single_le_sum (f := fun j => feeC c * c.Rj R₀ j ^ (D+12) * Real.exp (-(c.Rj R₀ j ^ c.ν)))
      (fun i _ => by have := R1 i; positivity) (Finset.mem_range.2 (Nat.lt_succ_self j))

#print axioms pow_small
#print axioms scalars
end FH.W13.L
