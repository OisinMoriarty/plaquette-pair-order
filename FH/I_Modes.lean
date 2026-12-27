/-
FH.I_Modes: the real-number and identity steps of Lemma I.5 (the working text.md 1887-1910): (I7), the discriminant (I10),
elimination (Step 6), summation over shells (Step 7).  `wedge_bound` has explicit constants, none depending on `ε`.
Named assumption left for a full proof of I.5: `Wedge` below, i.e. Steps 1-4 (orthogonality by momentum and charge, and the
bracket bound `C/N` from I.1 and I.3).
-/
import FH.I_Seed

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

/-- (I7): for `Kχ = eχ`, `⟨b†χ,Kb†χ⟩ + ⟨bχ,Kbχ⟩ = ⟨χ,[b,[K,b†]]χ⟩ + e(‖b†χ‖²+‖bχ‖²)`. -/
theorem I7_identity {n : Type*} [Fintype n] [DecidableEq n] (K b : Matrix n n ℂ) (hK : Herm K) (χ : Vec n) (e : ℝ)
    (he : act K χ = (e:ℂ) • χ) :
    ev (act bᴴ χ) K + ev (act b χ) K = ev χ (brk b (brk K bᴴ)) + e * (‖act bᴴ χ‖^2 + ‖act b χ‖^2 : ℝ) := by
  have h1 : ∀ A : Matrix n n ℂ, inner ℂ χ (act (A * K) χ) = (e:ℂ) * inner ℂ χ (act A χ) := by
    intro A; rw [act_mul, he, act_vsmul, inner_smul_right]
  have h2 : ∀ A : Matrix n n ℂ, inner ℂ χ (act (K * A) χ) = (e:ℂ) * inner ℂ χ (act A χ) := by
    intro A; rw [act_mul, ← inner_act, show Kᴴ = K from hK, he, inner_smul_left, Complex.conj_ofReal]
  have n1 : ((‖act bᴴ χ‖^2 : ℝ) : ℂ) = inner ℂ χ (act (b * bᴴ) χ) := by
    rw [act_mul, ← inner_act, inner_self_eq_norm_sq_to_K]; norm_cast
  have n2 : ((‖act b χ‖^2 : ℝ) : ℂ) = inner ℂ χ (act (bᴴ * b) χ) := by
    rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
  have e1 : ev (act bᴴ χ) K = inner ℂ χ (act (b * K * bᴴ) χ) := by
    unfold ev; rw [inner_act_left, conjTranspose_conjTranspose, ← act_mul, ← act_mul, mul_assoc]
  have e2 : ev (act b χ) K = inner ℂ χ (act (bᴴ * K * b) χ) := by
    unfold ev; rw [inner_act_left, ← act_mul, ← act_mul, mul_assoc]
  have e3 : brk b (brk K bᴴ) = b * K * bᴴ - (b * bᴴ) * K - K * (bᴴ * b) + bᴴ * K * b := by
    unfold brk; noncomm_ring
  push_cast
  have n1' := n1; have n2' := n2; push_cast at n1' n2'
  rw [e1, e2, e3, ev, act_add, act_sub, act_sub, inner_add_right, inner_sub_right, inner_sub_right, h1, h2, n1', n2']
  ring

/-- discriminant of a nonnegative quadratic in `λ` -/
lemma discr {a b c : ℝ} (ha : 0 ≤ a) (h : ∀ x : ℝ, 0 ≤ a - 2 * x * b + x^2 * c) : b^2 ≤ a * c := by
  by_cases hc : c = 0
  · subst hc
    by_contra hb
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have := h ((a + 1) / (2 * b))
    have e : a - 2 * ((a+1)/(2*b)) * b + ((a+1)/(2*b))^2 * 0 = -1 := by field_simp; ring
    linarith
  · have hc0 : 0 ≤ c := by
      by_contra hneg; push_neg at hneg
      by_cases hb0 : 0 ≤ b
      · have := h ((a + 1) / (-c) + 1)
        have t : 0 < (a+1)/(-c) := div_pos (by linarith) (by linarith)
        have t1 : (a+1)/(-c) * c = -(a+1) := by field_simp
        nlinarith
      · push_neg at hb0
        have := h (-((a + 1) / (-c) + 1))
        have t : 0 < (a+1)/(-c) := div_pos (by linarith) (by linarith)
        have t1 : (a+1)/(-c) * c = -(a+1) := by field_simp
        nlinarith
    have hc1 : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have := h (b / c)
    have e : a - 2 * (b/c) * b + (b/c)^2 * c = a - b^2 / c := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hc1] at this; exact this

set_option maxHeartbeats 1000000 in
/-- Steps 5 and 6 of Lemma I.5.  `n = N^{-1/2}`, so `h² = n³`, `1/N = n²`, `Nh² = n`.
`R = Re⟨w,JΨ⟩`, `Wy = ⟨w,Yw⟩`, `Wn = ‖w‖²`. -/
theorem wedge_bound {K n u h e R Wy Wn I S : ℝ} (hK : 1 ≤ K) (hn : 0 < n) (hn1 : n ≤ 1) (hu : 0 < u) (hh : h^2 = n^3)
    (he : 0 ≤ e ∧ e ≤ K * n^2) (hI : 0 ≤ I) (hS : 0 ≤ S)
    (hquad : ∀ x : ℝ, 0 ≤ (2 * e + K * n) - 2 * x * (h * R) + x^2 * (Wy + K * n * Wn))
    (hR : (n^2)⁻¹ * u * S / 2 ≤ R) (hWn : 0 ≤ Wn ∧ Wn ≤ 3 * S) (hWy : 0 ≤ Wy ∧ Wy ≤ K * I * n^2 + K * n^2 * S)
    (hCS : I^2 * n^2 ≤ u^2 * S) : I ≤ 3 * K * u^((2:ℝ)/3) + 10 * K * n^((1:ℝ)/2) := by
  have hd := discr (by nlinarith [he.1, mul_pos (by linarith : 0 < K) hn]) hquad
  have hK0 : 0 < K := by linarith
  -- u²S² ≤ 12K²(n⁴ I + 4 n³ S)
  have main : u^2 * S^2 ≤ 12 * K^2 * (n^4 * I + 4 * n^3 * S) := by
    have a1 : ((n^2)⁻¹ * u * S / 2)^2 ≤ R^2 := pow_le_pow_left₀ (by positivity) hR 2
    have a2 : 2 * e + K * n ≤ 3 * K * n := by nlinarith [he.2, mul_le_mul_of_nonneg_left hn1 (mul_pos hK0 hn).le]
    have a3 : Wy + K * n * Wn ≤ K * I * n^2 + 4 * K * n * S := by
      have b1 : K * n * Wn ≤ K * n * (3 * S) := mul_le_mul_of_nonneg_left hWn.2 (by positivity)
      have b2 : K * n^2 * S ≤ K * n * S := by
        have : n^2 ≤ n := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hK0.le) hS
      linarith [hWy.2]
    have a4 : (2 * e + K * n) * (Wy + K * n * Wn) ≤ 3 * K * n * (K * I * n^2 + 4 * K * n * S) :=
      mul_le_mul a2 a3 (by nlinarith [hWy.1, hWn.1, mul_nonneg (mul_pos hK0 hn).le hWn.1]) (by positivity)
    have a5 : n^3 * ((n^2)⁻¹ * u * S / 2)^2 ≤ 3 * K * n * (K * I * n^2 + 4 * K * n * S) := by
      calc _ ≤ n^3 * R^2 := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = (h * R)^2 := by rw [mul_pow, hh]
        _ ≤ _ := hd.trans a4
    have a6 : n^3 * ((n^2)⁻¹ * u * S / 2)^2 * (4 * n) = u^2 * S^2 := by field_simp; ring
    have a7 := mul_le_mul_of_nonneg_right a5 (show 0 ≤ 4 * n by positivity)
    rw [a6] at a7
    linarith [show 3 * K * n * (K * I * n^2 + 4 * K * n * S) * (4 * n) = 12 * K^2 * (n^4 * I + 4 * n^3 * S) by ring]
  by_cases hcase : 4 * n^3 * S ≤ n^4 * I
  · -- first term dominates
    have b1 : u^2 * S^2 ≤ 24 * K^2 * n^4 * I := by
      have := mul_le_mul_of_nonneg_left hcase (show 0 ≤ 12 * K^2 by positivity); linarith
    have b2 : (I^2 * n^2)^2 ≤ (u^2 * S)^2 := pow_le_pow_left₀ (by positivity) hCS 2
    have b3 : I^4 * n^4 ≤ (24 * K^2 * u^2 * I) * n^4 := by
      calc I^4 * n^4 = (I^2 * n^2)^2 := by ring
        _ ≤ (u^2 * S)^2 := b2
        _ = u^2 * (u^2 * S^2) := by ring
        _ ≤ u^2 * (24 * K^2 * n^4 * I) := mul_le_mul_of_nonneg_left b1 (by positivity)
        _ = _ := by ring
    have b4 := le_of_mul_le_mul_right b3 (by positivity : 0 < n^4)
    have b5 : I ≤ 3 * K * u^((2:ℝ)/3) := by
      rcases hI.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      have b6 : I^3 ≤ 24 * K^2 * u^2 := by
        have : I^3 * I ≤ 24 * K^2 * u^2 * I := by linarith [show I^3 * I = I^4 by ring]
        exact le_of_mul_le_mul_right this h0
      have b7 : (3 * K * u^((2:ℝ)/3))^3 = 27 * K^3 * u^2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (u^((2:ℝ)/3)), ← Real.rpow_mul hu.le]; norm_num
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [b7]
      have : K^2 ≤ K^3 := by nlinarith [sq_nonneg K]
      have t := mul_le_mul_of_nonneg_right this (sq_nonneg u)
      have t2 : 0 ≤ K^3 * u^2 := by positivity
      linarith
    have : 0 ≤ 10 * K * n^((1:ℝ)/2) := by positivity
    linarith
  · push_neg at hcase
    have hSpos : 0 < S := by
      rcases hS.eq_or_lt with h0 | h0
      · rw [← h0] at hcase; have : 0 ≤ n^4 * I := by positivity
        linarith
      · exact h0
    have b1 : (u^2 * S) * S ≤ (96 * K^2 * n^3) * S := by
      have := mul_le_mul_of_nonneg_left hcase.le (show 0 ≤ 12 * K^2 by positivity); linarith [show (u^2 * S) * S = u^2 * S^2 by ring]
    have b2 := le_of_mul_le_mul_right b1 hSpos
    have b3 : I^2 * n^2 ≤ (96 * K^2 * n) * n^2 := by linarith [show (96 * K^2 * n) * n^2 = 96 * K^2 * n^3 by ring]
    have b4 := le_of_mul_le_mul_right b3 (by positivity : 0 < n^2)
    have b5 : I ≤ 10 * K * n^((1:ℝ)/2) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (n^((1:ℝ)/2)), ← Real.rpow_mul hn.le]
      norm_num; nlinarith [mul_pos (pow_pos hK0 2) hn]
    have : 0 ≤ 3 * K * u^((2:ℝ)/3) := by positivity
    linarith

/-! ## Step 7 -/
lemma pinf_grid {L : ℕ} [NeZero L] {p : Site L} (hp : 0 < pinf p) : 2 * Real.pi / L ≤ pinf p := by
  have hL := Lpos (L := L)
  have key : ∀ k : ZMod L, 0 < |mom L k| → 2 * Real.pi / L ≤ |mom L k| := by
    intro k hk
    have h0 : rep L k ≠ 0 := by intro h; rw [abs_pos] at hk; apply hk; unfold mom; rw [h]; simp
    have h1 : (1:ℝ) ≤ |(rep L k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    unfold mom; rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by have := Real.pi_pos; positivity : (0:ℝ) < 2 * Real.pi)]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hL.le
  rcases le_total |pj p false| |pj p true| with h | h
  · have e : pinf p = |mom L p.2| := max_eq_right h
    rw [e] at hp ⊢; exact key _ hp
  · have e : pinf p = |mom L p.1| := max_eq_left h
    rw [e] at hp ⊢; exact key _ hp

/-- Step 7: dyadic summation with the number of shells at most `3 log(2N)`. -/
theorem shells {L : ℕ} [NeZero L] (I : Site L → ℝ) (hI : ∀ p, 0 ≤ I p) {A : ℝ} (hA : 0 ≤ A)
    (hsh : ∀ u, 0 < u → u ≤ 1/2 → ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then I p else 0)
      ≤ A * (u^((2:ℝ)/3) + u^2 + (Nn L)^(-(1/4):ℝ))) (u0 : ℝ) (h0 : 0 < u0) (h1 : u0 ≤ 1/2) :
    ∑ p : Site L, (if 0 < pinf p ∧ pinf p ≤ u0 then I p else 0) ≤ R2rhs (3 * A) u0 L := by
  have hL := Lpos (L := L)
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hN1 : 1 ≤ Nn L := by unfold Nn; nlinarith
  set q := (Nn L)^(-(1/4):ℝ)
  have hq : 0 ≤ q := by positivity
  have ind : ∀ M : ℕ, ∀ u, 0 < u → u ≤ 1/2 → u < 2^M * (2 * Real.pi / L) →
      ∑ p : Site L, (if 0 < pinf p ∧ pinf p ≤ u then I p else 0) ≤ 3 * A * u^((2:ℝ)/3) + 2 * A * u^2 + M * (A * q) := by
    intro M
    induction M with
    | zero =>
      intro u hu _ hlt
      rw [Finset.sum_eq_zero]
      · simp; positivity
      · intro p _; rw [if_neg]; rintro ⟨a, b⟩; have := pinf_grid a; rw [pow_zero, one_mul] at hlt; linarith
    | succ M ih =>
      intro u hu hu2 hlt
      have a := ih (u/2) (by linarith) (by linarith) (by rw [pow_succ] at hlt; linarith)
      have b := hsh u hu hu2
      have split : ∑ p : Site L, (if 0 < pinf p ∧ pinf p ≤ u then I p else 0)
          ≤ ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then I p else 0) + ∑ p : Site L, (if 0 < pinf p ∧ pinf p ≤ u/2 then I p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases c : 0 < pinf p ∧ pinf p ≤ u
        · rw [if_pos c]
          by_cases d : u/2 < pinf p
          · rw [if_pos ⟨d, c.2⟩, if_neg (fun h => absurd h.2 (not_le.mpr d))]; simp
          · rw [if_neg (fun h => d h.1), if_pos ⟨c.1, not_lt.mp d⟩]; simp
        · rw [if_neg c]; have := hI p; split_ifs <;> linarith
      have pw : (u/2)^((2:ℝ)/3) ≤ 2/3 * u^((2:ℝ)/3) := by
        rw [Real.div_rpow hu.le (by norm_num), div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
        rw [← Real.rpow_natCast ((2:ℝ)^((2:ℝ)/3)), ← Real.rpow_mul (by norm_num)]; norm_num
      have pw' := mul_le_mul_of_nonneg_left pw (show 0 ≤ 3 * A by positivity)
      push_cast
      nlinarith [sq_nonneg u, mul_nonneg hA (sq_nonneg u)]
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set M := ⌈Real.log L / Real.log 2⌉₊
  have hM : (L:ℝ) ≤ 2^M := by
    have := Nat.le_ceil (Real.log L / Real.log 2)
    rw [div_le_iff₀ (by linarith), ← Real.log_pow] at this
    exact (Real.log_le_log_iff hL (by positivity)).mp this
  have hlt : u0 < 2^M * (2 * Real.pi / L) := by
    have : 2 * Real.pi ≤ 2^M * (2 * Real.pi / L) := by
      rw [mul_div_assoc', le_div_iff₀ hL]; nlinarith [Real.pi_pos]
    linarith [Real.two_le_pi]
  have h := ind M u0 h0 h1 hlt
  have hM2 : (M:ℝ) ≤ 3 * Real.log (2 * Nn L) := by
    have a : (M:ℝ) < Real.log L / Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hlogL (by linarith))
    have b : Real.log L / Real.log 2 ≤ 2 * Real.log L := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have c : Real.log (2 * Nn L) = Real.log 2 + 2 * Real.log L := by
      unfold Nn; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [c]; linarith
  have h5 := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ A * q by positivity)
  unfold R2rhs
  nlinarith [mul_nonneg hA (sq_nonneg u0)]

/-- Named assumption: the conclusion of Steps 1-6 for all four wedges of one shell.  `wedge_bound` is Steps 5-6. -/
def Wedge (D : Local) (CT Ctr c Cβ A ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, InputAt D CT Ctr c Cβ ε μ L →
    ∀ ω, Canon D L ε μ ω → ∀ u, 0 < u → u ≤ 1/2 →
      ∑ p : Site L, (if u/2 < pinf p ∧ pinf p ≤ u then (ex ω ((bp D.bF p)ᴴ * bp D.bF p)).re else 0)
        ≤ A * (u^((2:ℝ)/3) + u^2 + (Nn L)^(-(1/4):ℝ))

lemma vst_state {n : Type*} [Fintype n] [DecidableEq n] {v : Vec n} (hv : ‖v‖ = 1) : IsState (vst v) := by
  refine normProj_state (G := {w | ∃ c : ℂ, w = c • v}) ⟨1, fun _ => v, one_pos, ⟨fun _ => hv, fun i j h => absurd (Subsingleton.elim i j) h⟩,
    fun _ => ⟨1, by simp⟩, ?_, by simp⟩
  rintro w ⟨c, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Lemma I.5 from the wedge bounds. -/
theorem I_5_of (D : Local) {CT Ctr c Cβ A ε1 : ℝ} (hA : 0 ≤ A) (h : Wedge D CT Ctr c Cβ A ε1) :
    I_5 D CT Ctr c Cβ (3 * A) ε1 := by
  intro ε h0 hl
  obtain ⟨Λ, H⟩ := h ε h0 hl
  refine ⟨Λ, fun L nz hev hL μ hin ω hω u0 hu hu2 => ?_⟩
  have hst : IsState ω := by
    rcases hω with ⟨χ, -, hm, rfl⟩ | h
    · exact vst_state hm.1
    · exact normProj_state h
  exact shells _ (fun p => ex_self_nonneg hst _) hA (H L nz hev hL μ hin ω hω) u0 hu hu2

#print axioms I7_identity
#print axioms wedge_bound
#print axioms I_5_of
end FH.HI
