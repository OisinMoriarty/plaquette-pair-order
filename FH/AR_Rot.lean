/-
FH.AR_Rot: the two local rotations (the working text.md l. 228-268), the finite-dimensional facts, proved. 
1. ‖R‖ ≤ 1/g₀ from k ≥ g₀ on Q, and ‖S_X(A)‖ ≤ ‖A‖/g₀ (A.3).
2. ‖W - θ off W‖ ≤ ‖W‖ for 0 ≤ θ ≤ 1 (l. 242, 262; θ = 1/2 and 1/(k+1)).
3. Cancellation in degrees 1 and 2 (l. 256).
4. A.4(1) for the concrete operators on every torus with L ≥ 4: the pairs e ≠ e' vanish by parity.
-/
import FH.A_Rot
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open Matrix FH.A

section abs
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem nrm_sq (v : κ → ℂ) : (nrm v)^2 = (star v ⬝ᵥ v).re := by
  unfold nrm; rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; simp

theorem dot_le (v w : κ → ℂ) : (star v ⬝ᵥ w).re ≤ nrm v * nrm w := by
  have := re_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ κ) (WithLp.toLp 2 w)
  refine le_trans (le_of_eq ?_) this
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem adj_dot (A : Matrix κ κ ℂ) (v w : κ → ℂ) : star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec]

theorem pyth {v w : κ → ℂ} (h : star v ⬝ᵥ w = 0) : (nrm (v + w))^2 = (nrm v)^2 + (nrm w)^2 := by
  have h' : star w ⬝ᵥ v = 0 := by
    have := congrArg star h; rw [star_dotProduct, star_star, star_zero] at this
    exact this
  rw [nrm_sq, nrm_sq, nrm_sq, star_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h']; simp

theorem split_sq {P : Matrix κ κ ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (v : κ → ℂ) :
    (nrm v)^2 = (nrm (P *ᵥ v))^2 + (nrm ((1 - P) *ᵥ v))^2 := by
  rw [← pyth]
  · congr 2; rw [← add_mulVec]; simp
  · rw [adj_dot, hP, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec, dotProduct_zero]

theorem OpLe_of_sq {B : Matrix κ κ ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, (nrm (B *ᵥ v))^2 ≤ c^2 * (nrm v)^2) : OpLe B c :=
  ⟨hc, fun v => by
    have := h v; rw [← mul_pow] at this
    exact (sq_le_sq₀ (nrm_nonneg _) (mul_nonneg hc (nrm_nonneg _))).1 this⟩

theorem proj_le {P : Matrix κ κ ℂ} (hP : Pᴴ = P) (hPP : P * P = P) : OpLe P 1 :=
  OpLe_of_sq zero_le_one fun v => by rw [split_sq hP hPP v]; nlinarith [sq_nonneg (nrm ((1-P) *ᵥ v))]

/-- `‖R_X‖ ≤ 1/g₀`, because `k ≥ g₀` on `Q_X`. -/
theorem R_le {R P k : Matrix κ κ ℂ} {g : ℝ} (hg : 0 < g) (h3 : k * R = 1 - P) (h5 : P * R = 0) (hQ : OpLe (1 - P) 1)
    (hk : ∀ v, g * (nrm ((1 - P) *ᵥ v))^2 ≤ (star v ⬝ᵥ (k *ᵥ v)).re) : OpLe R (1/g) := by
  refine ⟨by positivity, fun v => ?_⟩
  set w := R *ᵥ v
  have e1 : (1 - P) *ᵥ w = w := by simp only [w, mulVec_mulVec, sub_mul, one_mul, h5, sub_zero]
  have e2 : k *ᵥ w = (1 - P) *ᵥ v := by simp only [w, mulVec_mulVec, h3]
  have h := hk w; rw [e1, e2] at h
  have h1 := (dot_le w ((1 - P) *ᵥ v)).trans (mul_le_mul_of_nonneg_left (hQ.2 v) (nrm_nonneg w))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hg]
  rcases eq_or_lt_of_le (nrm_nonneg w) with h0 | h0
  · rw [← h0, zero_mul]; exact nrm_nonneg _
  · nlinarith

/-- **A.3, norm**: `‖S_X(A)‖ ≤ ‖A‖/g₀`. -/
theorem genS_le {R P A : Matrix κ κ ℂ} {c g : ℝ} (hg : 0 < g) (hP : Pᴴ = P) (hPP : P * P = P) (hRa : Rᴴ = R)
    (h5 : P * R = 0) (h6 : R * P = 0) (hR : OpLe R (1/g)) (hA : OpLe A c) : OpLe (genS R P A) (c/g) := by
  have hc := hA.1
  refine OpLe_of_sq (by positivity) fun v => ?_
  have hp := proj_le hP hPP
  have e : genS R P A *ᵥ v = (R * A) *ᵥ (P *ᵥ v) + (-(P * A * R)) *ᵥ v := by
    unfold genS; rw [sub_mulVec, neg_mulVec, mulVec_mulVec]; abel
  have hR1 : R *ᵥ v = R *ᵥ ((1 - P) *ᵥ v) := by rw [mulVec_mulVec, mul_sub, mul_one, h6, sub_zero]
  have b1 : nrm ((R * A) *ᵥ (P *ᵥ v)) ≤ c/g * nrm (P *ᵥ v) := by
    refine ((hR.mul hA).2 _).trans (le_of_eq (by ring))
  have b2 : nrm ((-(P * A * R)) *ᵥ v) ≤ c/g * nrm ((1 - P) *ᵥ v) := by
    have : nrm ((-(P * A * R)) *ᵥ v) = nrm ((P * A) *ᵥ (R *ᵥ ((1-P) *ᵥ v))) := by
      rw [← hR1, mulVec_mulVec, neg_mulVec]; unfold nrm; rw [WithLp.toLp_neg, norm_neg]
    rw [this]
    calc _ ≤ 1 * c * nrm (R *ᵥ ((1-P) *ᵥ v)) := (hp.mul hA).2 _
      _ ≤ 1 * c * (1/g * nrm ((1-P) *ᵥ v)) := by gcongr; exact hR.2 _
      _ = _ := by ring
  rw [e, pyth, split_sq hP hPP v]
  · have := pow_le_pow_left₀ (nrm_nonneg _) b1 2; have := pow_le_pow_left₀ (nrm_nonneg _) b2 2
    rw [mul_pow] at *; linarith
  · rw [adj_dot, conjTranspose_mul, hRa]
    rw [neg_mulVec]
    simp only [mulVec_neg, mulVec_mulVec]
    have : Aᴴ * R * (P * A * R) = 0 := by rw [mul_assoc, ← mul_assoc R, ← mul_assoc R, h6]; simp
    rw [this]; simp

theorem ople_smul {A : Matrix κ κ ℂ} {a : ℝ} (hA : OpLe A a) {s : ℝ} (hs : 0 ≤ s) : OpLe ((s:ℂ) • A) (s * a) :=
  ⟨mul_nonneg hs hA.1, fun v => by
    rw [smul_mulVec]; unfold nrm; rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2 v) hs⟩
theorem ople_add {A B : Matrix κ κ ℂ} {a b : ℝ} (hA : OpLe A a) (hB : OpLe B b) : OpLe (A + B) (a + b) :=
  ⟨add_nonneg hA.1 hB.1, fun v => by
    rw [add_mulVec]; exact (nrm_add _ _).trans ((add_le_add (hA.2 v) (hB.2 v)).trans (le_of_eq (by ring)))⟩

/-- **l. 242 and 262**: `‖W - θ off W‖ ≤ ‖W‖` for `0 ≤ θ ≤ 1` (convex combination of `W` and `(1-2P)W(1-2P)`). `PWP = 0` is not used. -/
theorem half_off {P W : Matrix κ κ ℂ} {w θ : ℝ} (hP : Pᴴ = P) (hPP : P * P = P) (hW : OpLe W w) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    OpLe (W - (θ:ℂ) • offX P W) w := by
  have hU : OpLe (1 - (2:ℂ) • P) 1 := OpLe_of_sq zero_le_one fun v => by
    have hUU : (1 - (2:ℂ) • P)ᴴ * (1 - (2:ℂ) • P) = 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, hP]; simp only [conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP]
      simp; module
    rw [nrm_sq, adj_dot, mulVec_mulVec, hUU, one_mulVec, ← nrm_sq]; simp
  have e : W - (θ:ℂ) • offX P W = ((1 - θ/2 : ℝ) : ℂ) • W + ((θ/2 : ℝ) : ℂ) • ((1 - (2:ℂ) • P) * W * (1 - (2:ℂ) • P)) := by
    unfold offX
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, mul_assoc]
    push_cast; module
  rw [e]
  have := ople_add (ople_smul hW (by linarith : 0 ≤ 1 - θ/2)) (ople_smul ((hU.mul hW).mul hU) (by linarith : 0 ≤ θ/2))
  convert this using 1; ring

/-- **Degree 1**: `[S₁,H₀] + W = Q W Q` per edge. -/
theorem degree1 {S H0 P W : Matrix κ κ ℂ} (h : S * H0 - H0 * S = - offX P W) (h3 : P * W * P = 0) :
    (S * H0 - H0 * S) + W = (1 - P) * W * (1 - P) := by
  rw [h]; unfold offX
  simp only [sub_mul, mul_sub, one_mul, mul_one]; rw [h3]; abel

/-- **Degree 2**: the coefficient of `ε²` in `e^{ε²S₂}e^{εS₁}(H₀+εW)e^{-εS₁}e^{-ε²S₂}` is `A₂ - off A₂`. Here `O₁ = Σ off W_e`,
`O₂ = Σ off_X A₂`, `A₂ = [S₁, W - ½O₁]`. -/
theorem degree2 {S1 S2 H0 W O1 O2 A2 : Matrix κ κ ℂ} (h1 : S1 * H0 - H0 * S1 = -O1) (h2 : S2 * H0 - H0 * S2 = -O2)
    (hA : A2 = S1 * (W - (1/2:ℂ) • O1) - (W - (1/2:ℂ) • O1) * S1) :
    (1/2:ℂ) • (S1 * (S1 * H0 - H0 * S1) - (S1 * H0 - H0 * S1) * S1) + (S1 * W - W * S1) + (S2 * H0 - H0 * S2) = A2 - O2 := by
  rw [h1, h2, hA]
  simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]; module

/-- `B - off B = PBP + QBQ` -/
theorem diag_part (P B : Matrix κ κ ℂ) : B - offX P B = P * B * P + (1 - P) * B * (1 - P) := by unfold offX; noncomm_ring

/-- graded commutation with `Θ` -/
def Gr (Θ : Matrix κ κ ℂ) (s : ℂ) (A : Matrix κ κ ℂ) : Prop := A * Θ = s • (Θ * A)
theorem Gr.mul {Θ A B : Matrix κ κ ℂ} {s t : ℂ} (hA : Gr Θ s A) (hB : Gr Θ t B) : Gr Θ (s*t) (A * B) := by
  unfold Gr at *; rw [mul_assoc, hB, mul_smul_comm, ← mul_assoc, hA, smul_mul_assoc, smul_smul, mul_assoc, mul_comm t]
theorem Gr.add {Θ A B : Matrix κ κ ℂ} {s : ℂ} (hA : Gr Θ s A) (hB : Gr Θ s B) : Gr Θ s (A + B) := by
  unfold Gr at *; rw [add_mul, hA, hB, mul_add, smul_add]
theorem Gr.sub {Θ A B : Matrix κ κ ℂ} {s : ℂ} (hA : Gr Θ s A) (hB : Gr Θ s B) : Gr Θ s (A - B) := by
  unfold Gr at *; rw [sub_mul, hA, hB, mul_sub, smul_sub]
theorem Gr.neg {Θ A : Matrix κ κ ℂ} {s : ℂ} (hA : Gr Θ s A) : Gr Θ s (-A) := by
  unfold Gr at *; rw [neg_mul, hA, mul_neg, smul_neg]
theorem Gr.smul {Θ A : Matrix κ κ ℂ} {s : ℂ} (c : ℂ) (hA : Gr Θ s A) : Gr Θ s (c • A) := by
  unfold Gr at *; rw [smul_mul_assoc, hA, mul_smul_comm, smul_comm]
theorem Gr.sum {ι : Type*} {Θ : Matrix κ κ ℂ} {A : ι → Matrix κ κ ℂ} {s : ℂ} (F : Finset ι) (h : ∀ i ∈ F, Gr Θ s (A i)) : Gr Θ s (∑ i ∈ F, A i) := by
  unfold Gr at *; rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]; exact Finset.sum_congr rfl h
theorem Gr.one (Θ : Matrix κ κ ℂ) : Gr Θ 1 1 := by unfold Gr; simp
/-- compression of an odd operator between vectors fixed by `Θ` -/
theorem Gr.vanish {Θ A P P' : Matrix κ κ ℂ} (hA : Gr Θ (-1) A) (h1 : P * Θ = P) (h2 : Θ * P' = P') : P * A * P' = 0 := by
  unfold Gr at hA
  have : P * A * P' = -(P * A * P') := by
    calc P * A * P' = P * A * (Θ * P') := by rw [h2]
      _ = P * (A * Θ) * P' := by simp only [mul_assoc]
      _ = -((P * Θ) * A * P') := by rw [hA]; simp only [neg_one_smul, mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [h1]
  have h : (2:ℂ) • (P * A * P') = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
end abs

/-! ## Parity of one plaquette -/
section par
variable {P : Type} [Fintype P] [DecidableEq P] (rk : P × I1 → ℕ)
def nx (x : P) (S : Finset (P × I1)) : ℕ := (S.filter fun m => m.1 = x).card
/-- `(-1)^{number of electrons at x}` -/
def Th (x : P) : Op (P × I1) := diagonal fun S => (-1)^nx x S

theorem ann_gr (x : P) (m : P × I1) : Gr (Th x) (if m.1 = x then -1 else 1) (ann rk m) := by
  unfold Gr Th; ext T S
  rw [mul_diagonal, smul_apply, diagonal_mul]
  unfold ann
  by_cases h : m ∈ S ∧ T = S.erase m
  · rw [if_pos h]; obtain ⟨h1, rfl⟩ := h
    unfold nx; rw [Finset.filter_erase]
    by_cases hx : m.1 = x
    · have : m ∈ S.filter fun m => m.1 = x := Finset.mem_filter.2 ⟨h1, hx⟩
      rw [if_pos hx, ← Finset.card_erase_add_one this, pow_succ]; simp; ring
    · rw [if_neg hx, Finset.erase_eq_of_notMem (by simp [hx])]; simp; ring
  · rw [if_neg h]; simp
theorem cre_gr (x : P) (m : P × I1) : Gr (Th x) (if m.1 = x then -1 else 1) (cre rk m) := by
  have h := congrArg conjTranspose (ann_gr rk x m)
  have hT : (Th x : Op (P × I1))ᴴ = Th x := by unfold Th; rw [diagonal_conjTranspose]; congr 1; funext S; simp
  unfold Gr; unfold cre
  rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, hT] at h
  rw [h, smul_smul]; split_ifs <;> simp

variable {rk}
theorem W_gr {l : Lay P I1} (hl : l.emb = id) (r : ℝ) {x y : P} (hxy : x ≠ y) (z : P) :
    Gr (Th z) (if z = x ∨ z = y then -1 else 1) (WW l r x y) := by
  unfold WW
  refine Gr.neg (Gr.sum _ fun s _ => Gr.sum _ fun i _ => Gr.sum _ fun j _ => Gr.smul _ (Gr.add ?_ ?_))
  · have := (cre_gr l.rk z (x, l.emb (i,s))).mul (ann_gr l.rk z (y, l.emb (j,s)))
    convert this using 1
    by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all [eq_comm]
  · have := (cre_gr l.rk z (y, l.emb (j,s))).mul (ann_gr l.rk z (x, l.emb (i,s)))
    convert this using 1
    by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all [eq_comm]

theorem bil_gr {l : Lay P I1} (x z : P) (i j : I1) : Gr (Th z) 1 ((ann l.rk (x, l.emb i))ᴴ * ann l.rk (x, l.emb j)) := by
  have := (cre_gr l.rk z (x, l.emb i)).mul (ann_gr l.rk z (x, l.emb j))
  convert this using 1; split_ifs <;> simp
theorem hh_gr {l : Lay P I1} (d : Loc) (x z : P) : Gr (Th z) 1 (hh l d x) := by
  have hN : ∀ s, Gr (Th z) 1 (NN l x s) := fun s => Gr.sum _ fun j _ => bil_gr x z _ _
  unfold hh hraw Ntot
  refine Gr.sub (Gr.sub (Gr.add (Gr.neg (Gr.sum _ fun j _ => Gr.sum _ fun s _ => (bil_gr x z _ _).add (bil_gr x z _ _)))
    (Gr.smul _ (Gr.sum _ fun j _ => ?_))) (Gr.smul _ (Gr.one _))) (Gr.smul _ (((hN _).add (hN _)).sub (Gr.smul _ (Gr.one _))))
  have := (bil_gr (l := l) x z (j,true) (j,true)).mul (bil_gr (l := l) x z (j,false) (j,false))
  rw [one_mul] at this; exact this

/-! `p_x` -/
variable {l : Lay P I1} {d : Loc}
theorem at_card (hl : l.emb = id) (x : P) (S : Finset (P × I1)) : (at' l x S).card = nx x S := by
  unfold at' nx
  refine Finset.card_bij (fun m _ => (x, m.2)) (fun m hm => ?_) (fun a _ b _ h => ?_) (fun m hm => ?_)
  · simp [hl] at hm; simp [hm]
  · simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext rfl h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    refine ⟨((), m.2), by rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hl]; exact (show (x, m.2) = m from Prod.ext h2.symm rfl) ▸ h1, Prod.ext h2.symm rfl⟩
theorem v_even (hd : d.OK) {a : Bool} {S : Finset (Unit × I1)} (h : d.v a S ≠ 0) : (-1:ℂ)^S.card = 1 := by
  cases a
  · rw [hd.mem2.1 S h]; norm_num
  · rw [hd.mem4.1 S h]; norm_num

theorem pp_eq (hl : l.emb = id) (x : P) (T S : Finset (P × I1)) : pp l d x T S =
    if (∀ m : P × I1, m.1 ≠ x → (m ∈ T ↔ m ∈ S)) then ∑ a : Bool, d.v a (at' l x T) * d.v a (at' l x S) else 0 := by
  unfold pp; refine if_congr ?_ rfl rfl
  refine forall_congr' fun m => ?_
  have : (∀ i, m ≠ (x, l.emb i)) ↔ m.1 ≠ x := by
    rw [hl]; constructor
    · intro h h1; exact h m.2 (Prod.ext h1 rfl)
    · intro h i h1; exact h (by rw [h1])
  rw [this]

theorem pp_Th (hl : l.emb = id) (hd : d.OK) (x : P) : pp l d x * Th x = pp l d x ∧ Th x * pp l d x = pp l d x := by
  unfold Th
  constructor <;> ext T S
  · rw [mul_diagonal, pp_eq hl]; split_ifs
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : d.v a (at' l x S) = 0
      · simp [h]
      · have := v_even hd h; rw [at_card hl] at this; rw [this, mul_one]
    · simp
  · rw [diagonal_mul, pp_eq hl]; split_ifs
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : d.v a (at' l x T) = 0
      · simp [h]
      · have := v_even hd h; rw [at_card hl] at this; rw [this, one_mul]
    · simp
theorem pp_gr (hl : l.emb = id) (hd : d.OK) (x z : P) : Gr (Th z) 1 (pp l d x) := by
  unfold Gr; rw [one_smul]
  by_cases h : z = x
  · subst h; rw [(pp_Th hl hd z).1, (pp_Th hl hd z).2]
  · unfold Th; ext T S; rw [mul_diagonal, diagonal_mul, pp_eq hl]
    split_ifs with h1
    · have : nx z S = nx z T := by
        unfold nx; congr 1; ext m; simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h2, h3⟩ <;> refine ⟨?_, h3⟩
        · exact (h1 m (by rw [h3]; exact h)).2 h2
        · exact (h1 m (by rw [h3]; exact h)).1 h2
      rw [this, mul_comm]
    · simp

/-- entries of a product of two local operators at different plaquettes -/
theorem pp_mul (hl : l.emb = id) {x y : P} (hxy : x ≠ y) (T S : Finset (P × I1)) : (pp l d x * pp l d y) T S =
    if (∀ m : P × I1, m.1 ≠ x → m.1 ≠ y → (m ∈ T ↔ m ∈ S)) then
      (∑ a : Bool, d.v a (at' l x T) * d.v a (at' l x S)) * (∑ a : Bool, d.v a (at' l y T) * d.v a (at' l y S)) else 0 := by
  rw [Matrix.mul_apply]
  set U0 : Finset (P × I1) := Finset.univ.filter fun m => if m.1 = x then m ∈ S else m ∈ T with hU0
  have m1 : ∀ m : P × I1, m.1 = x → (m ∈ U0 ↔ m ∈ S) := fun m h => by simp [hU0, h]
  have m2 : ∀ m : P × I1, m.1 ≠ x → (m ∈ U0 ↔ m ∈ T) := fun m h => by simp [hU0, h]
  have a1 : at' l x U0 = at' l x S := by ext m; simp only [at', Finset.mem_filter]; rw [m1 _ rfl]
  have a2 : at' l y U0 = at' l y T := by ext m; simp only [at', Finset.mem_filter]; rw [m2 _ (fun h => hxy h.symm)]
  rw [Finset.sum_eq_single U0]
  · rw [pp_eq hl, pp_eq hl, if_pos (fun m h => (m2 m h).symm), a1, a2]
    by_cases h : ∀ m : P × I1, m.1 ≠ x → m.1 ≠ y → (m ∈ T ↔ m ∈ S)
    · rw [if_pos h, if_pos]
      intro m hm; by_cases h1 : m.1 = x
      · exact m1 m h1
      · rw [m2 m h1]; exact h m h1 hm
    · rw [if_neg h, if_neg, mul_zero]
      intro h'; apply h; intro m h1 h2; rw [← m2 m h1]; exact h' m h2
  · intro U _ hU
    rw [pp_eq hl, pp_eq hl]
    by_cases h1 : ∀ m : P × I1, m.1 ≠ x → (m ∈ T ↔ m ∈ U)
    · by_cases h2 : ∀ m : P × I1, m.1 ≠ y → (m ∈ U ↔ m ∈ S)
      · exact absurd (by
          ext m; by_cases h : m.1 = x
          · rw [m1 m h]; exact h2 m (by rw [h]; exact hxy)
          · rw [m2 m h]; exact (h1 m h).symm) hU
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- "the factors commute" -/
theorem pp_comm (hl : l.emb = id) (x y : P) : pp l d x * pp l d y = pp l d y * pp l d x := by
  by_cases h : x = y
  · rw [h]
  · ext T S; rw [pp_mul hl h, pp_mul hl (Ne.symm h), mul_comm (∑ a : Bool, _)]
    refine if_congr ?_ rfl rfl
    exact forall_congr' fun m => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- `P_X` does not depend on the order of its factors -/
theorem PX_unique (hl : l.emb = id) {X : Finset P} {B B' : Op (P × I1)} (h : IsPX l d X B) (h' : IsPX l d X B') : B = B' := by
  obtain ⟨xs, h1, h2, rfl⟩ := h; obtain ⟨ys, h3, h4, rfl⟩ := h'
  have hp : xs.Perm ys := by
    rw [← h4] at h2
    exact List.perm_of_nodup_nodup_toFinset_eq h1 h3 h2
  refine (hp.map _).prod_eq' ?_
  refine List.pairwise_map.2 (List.pairwise_of_forall fun a b => ?_)
  exact pp_comm hl a b

theorem PX_Th (hl : l.emb = id) (hd : d.OK) {X : Finset P} {B : Op (P × I1)} (h : IsPX l d X B) (z : P) :
    Gr (Th z) 1 B ∧ (z ∈ X → B * Th z = B ∧ Th z * B = B) := by
  obtain ⟨xs, -, rfl, rfl⟩ := h
  have g : ∀ xs : List P, Gr (Th z) 1 (xs.map (pp l d)).prod := fun xs => by
    induction xs with
    | nil => simpa using Gr.one _
    | cons a xs ih => rw [List.map_cons, List.prod_cons]; have := (pp_gr hl hd a z).mul ih; rwa [one_mul] at this
  refine ⟨g xs, fun hz => ?_⟩
  have hz' : z ∈ xs := List.mem_toFinset.1 hz
  have h1 : (xs.map (pp l d)).prod * Th z = (xs.map (pp l d)).prod := by
    clear hz
    induction xs with
    | nil => simp at hz'
    | cons a xs ih =>
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.1 hz' with rfl | h
      · have := g xs; unfold Gr at this; rw [one_smul] at this
        rw [mul_assoc, this, ← mul_assoc, (pp_Th hl hd z).1]
      · rw [mul_assoc, ih h]
  refine ⟨h1, ?_⟩
  have := g xs; unfold Gr at this; rw [one_smul] at this; rw [← this, h1]
end par

/-! ## A.4(1) on the torus -/
section torus
variable {L : ℕ} [NeZero L] {l : Lay (Tor L) I1} {d : Loc} (D : RotData L l d)

theorem RX_facts (hl : l.emb = id) (X : Finset (Tor L)) : kX l d X * D.RX X = 1 - D.PX X ∧ D.RX X * kX l d X = 1 - D.PX X ∧
    D.RX X * D.PX X = 0 ∧ D.PX X * D.RX X = 0 ∧ D.PX X * D.PX X = D.PX X := by
  obtain ⟨Pr, h0, h1, h2, h3, h4⟩ := D.hR X
  have e := PX_unique hl (D.hP X) h0
  rw [e]; refine ⟨h1, h2, h3, h4, ?_⟩
  have : Pr * (1 - Pr) = 0 := by rw [← h2, ← mul_assoc, h4, zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm

theorem RX_gr (hl : l.emb = id) (hd : d.OK) (X : Finset (Tor L)) (z : Tor L) : Gr (Th z) 1 (D.RX X) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := RX_facts D hl X
  have hk : kX l d X * Th z = Th z * kX l d X := by
    have : Gr (Th z) 1 (kX l d X) := Gr.sum _ fun x _ => hh_gr d x z
    unfold Gr at this; rwa [one_smul] at this
  have hp : D.PX X * Th z = Th z * D.PX X := by
    have := (PX_Th hl hd (D.hP X) z).1; unfold Gr at this; rwa [one_smul] at this
  unfold Gr; rw [one_smul]
  have hq : (1 - D.PX X) * Th z = Th z * (1 - D.PX X) := by rw [sub_mul, hp, one_mul, mul_sub, mul_one]
  have r1 : D.RX X * (1 - D.PX X) = D.RX X := by rw [mul_sub, mul_one, h3, sub_zero]
  have r2 : (1 - D.PX X) * D.RX X = D.RX X := by rw [sub_mul, one_mul, h4, sub_zero]
  calc D.RX X * Th z = D.RX X * ((1 - D.PX X) * Th z) := by rw [← mul_assoc, r1]
    _ = D.RX X * (Th z * (1 - D.PX X)) := by rw [hq]
    _ = D.RX X * (Th z * kX l d X) * D.RX X := by rw [← h1]; simp only [mul_assoc]
    _ = (D.RX X * kX l d X) * Th z * D.RX X := by rw [← hk]; simp only [mul_assoc]
    _ = (Th z * (1 - D.PX X)) * D.RX X := by rw [h2, hq]
    _ = _ := by rw [mul_assoc, r2]

theorem step_ne (hL : 2 ≤ L) (b : Bool) (x : Tor L) : x ≠ step L b x := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    haveI : Fact (1 < L) := ⟨hL⟩; exact one_ne_zero
  intro h; cases b <;> simp [step, Prod.ext_iff] at h <;> exact h1 h

/-- for `L ≥ 3` two different edges do not have the same two ends -/
theorem edge_of_ends (hL : 3 ≤ L) {e e' : Edge L} (h1 : e.1 ∈ eset L e') (h2 : step L e.2 e.1 ∈ eset L e') : e = e' := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have n1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have n2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h; have h3 : ((2:ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 L).1 h3); omega
  obtain ⟨⟨x1, x2⟩, b⟩ := e; obtain ⟨⟨y1, y2⟩, b'⟩ := e'
  simp only [eset, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  cases b <;> cases b' <;> simp only [step, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq] at h1 h2 ⊢ <;>
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [add_assoc]

/-- **Lemma A.4(1)**, for the concrete operators, `L ≥ 3` (the text has `L ≥ 4`), with no property of `r`. -/
theorem A_4_1 (hL : 3 ≤ L) (hl : l.emb = id) (hd : d.OK) :
    ∑ e : Edge L, ∑ e' : Edge L, (if meets e e' then
        D.PX (eset L e ∪ eset L e') * D.A2 e e' * D.PX (eset L e ∪ eset L e') else 0)
      = - ∑ e, D.PX (eset L e) * D.W e * D.RX (eset L e) * D.W e * D.PX (eset L e) := by
  have hW : ∀ (e : Edge L) z, Gr (Th z) (if z ∈ eset L e then -1 else 1) (D.W e) := fun e z => by
    have := W_gr hl D.r (step_ne (by omega) e.2 e.1) z
    unfold RotData.W; convert this using 2; simp [eset]
  have hS : ∀ (e : Edge L) z, z ∈ eset L e → Gr (Th z) (-1) (D.S1e e) := fun e z hz => by
    have h1 := hW e z; rw [if_pos hz] at h1
    have h2 := RX_gr D hl hd (eset L e) z
    have h3 := (PX_Th hl hd (D.hP (eset L e)) z).1
    unfold RotData.S1e genS
    have a := (h2.mul h1).mul h3; have b := (h3.mul h1).mul h2
    simp only [one_mul, mul_one] at a b; exact a.sub b
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single e]
  · have hm : meets e e := by unfold meets; rw [Finset.inter_self]; exact ⟨e.1, by simp [eset]⟩
    rw [if_pos hm, Finset.union_self]
    obtain ⟨-, -, h3, h4, h5⟩ := RX_facts D hl (eset L e)
    have hz : e.1 ∈ eset L e := by simp [eset]
    have h6 := (PX_Th hl hd (D.hP (eset L e)) e.1).2 hz
    have h7 := hW e e.1; rw [if_pos hz] at h7
    exact A_4_item1_same h5 h3 h4 (h7.vanish h6.1 h6.2)
  · intro e' _ hne
    by_cases hm : meets e e'
    · rw [if_pos hm]
      obtain ⟨z, hz, hz'⟩ : ∃ z ∈ eset L e, z ∉ eset L e' := by
        by_contra h; push_neg at h
        exact hne (edge_of_ends hL (h _ (by simp [eset])) (h _ (by simp [eset]))).symm
      have h6 := (PX_Th hl hd (D.hP (eset L e ∪ eset L e')) z).2 (Finset.mem_union_left _ hz)
      have h7 := hW e' z; rw [if_neg hz'] at h7
      have h8 := (PX_Th hl hd (D.hP (eset L e')) z).1
      have h9 : Gr (Th z) 1 (D.W e' - (1/2 : ℂ) • offX (D.PX (eset L e')) (D.W e')) := by
        have hq := (Gr.one (Th z)).sub h8
        have a := (h8.mul h7).mul hq; have b := (hq.mul h7).mul h8
        simp only [one_mul, mul_one] at a b
        exact h7.sub (Gr.smul _ (a.add b))
      have h10 : Gr (Th z) (-1) (D.A2 e e') := by
        have a := (hS e z hz).mul h9; have b := h9.mul (hS e z hz)
        simp only [one_mul, mul_one] at a b; exact a.sub b
      exact h10.vanish h6.1 h6.2
    · rw [if_neg hm]
  · intro h; exact absurd (Finset.mem_univ _) h
end torus

#print axioms genS_le
#print axioms R_le
#print axioms half_off
#print axioms degree2
#print axioms A_4_1
end FH.AR
