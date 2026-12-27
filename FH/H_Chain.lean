/-
FH.H_Chain: Part H of the working text.md as applications.
* exponentials of commuting Hermitian matrices, Gibbs weights of a diagonal conserved charge, tangent inequality for `Π`
* `H_14_of`: (Z1) from `Z(±u_*)/Z(0) ≤ 1+δ`          * `H_19_of`: choice in the Gibbs basis
* `H_20_of`: gain of the pure model                    * `H_21_of`: slope and matched trial
* `H_22a_of`                                           * ladder and closing steps of H.18 and H.16; scaling remark on H.4
-/
import FH.H_Fin

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

section Comm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `M X = c X` gives `f(M) X = f(c) X` -/
lemma fcal_eig {M : Matrix n n ℂ} (hM : Herm M) (f : ℝ → ℂ) (X : Matrix n n ℂ) (c : ℝ) (h : M * X = (c:ℂ) • X) :
    fcal M f * X = f c • X := by
  set U := eU M hM
  have h1 : diagonal (fun i => (eE M hM i : ℂ)) * (Uᴴ * X) = (c:ℂ) • (Uᴴ * X) := by
    have : Uᴴ * (M * X) = (c:ℂ) • (Uᴴ * X) := by rw [h, mul_smul_comm]
    rw [← this]
    conv_rhs => rw [eU_spec M hM]
    calc _ = 1 * diagonal (fun i => (eE M hM i : ℂ)) * (Uᴴ * X) := by rw [one_mul]
      _ = _ := by rw [← eU_mul' M hM]; simp only [mul_assoc, U]
  have h2 : diagonal (fun i => f (eE M hM i)) * (Uᴴ * X) = f c • (Uᴴ * X) := by
    ext i j
    have := congrFun (congrFun h1 i) j
    rw [diagonal_mul, smul_apply, smul_eq_mul] at this ⊢
    by_cases hz : (Uᴴ * X) i j = 0
    · rw [hz]; simp
    · have h3 := mul_right_cancel₀ hz this
      rw [Complex.ofReal_injective h3]
  rw [fcal_def hM, mul_assoc, mul_assoc, h2, mul_smul_comm, ← mul_assoc, eU_mul, one_mul]

/-- spectral projection -/
def spj (M : Matrix n n ℂ) (a : ℝ) : Matrix n n ℂ := fcal M fun x => if x = a then 1 else 0
lemma spj_sum {M : Matrix n n ℂ} (hM : Herm M) : ∑ a ∈ Finset.univ.image (eE M hM), spj M a = 1 := by
  simp only [spj, fcal_def hM]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have : ∑ a ∈ Finset.univ.image (eE M hM), diagonal (fun i => if eE M hM i = a then (1:ℂ) else 0) = 1 := by
    ext i j
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases h : i = j
    · subst h; simp only [diagonal_apply_eq, one_apply_eq]
      rw [Finset.sum_ite_eq]; simp
    · simp [h]
  rw [this, mul_one, eU_mul]
lemma spj_mul {M : Matrix n n ℂ} (hM : Herm M) (a : ℝ) : M * spj M a = (a:ℂ) • spj M a := by
  conv_lhs => rw [show M = fcal M (fun x => (x:ℂ)) from (fcal_id hM).symm]
  conv_lhs => rw [spj, fcal_id hM]
  have h1 := fcal_mul hM (fun x => (x:ℂ)) (fun x => if x = a then 1 else 0)
  rw [fcal_id hM] at h1
  rw [h1]
  have : (fun x : ℝ => (x:ℂ) * (if x = a then 1 else 0)) = fun x => (a:ℂ) * (if x = a then 1 else 0) := by
    funext x; split_ifs with h
    · rw [h]
    · simp
  rw [this, spj, fcal_def hM, fcal_def hM]
  rw [show (diagonal fun i => (a:ℂ) * (if eE M hM i = a then (1:ℂ) else 0)) = (a:ℂ) • diagonal fun i => if eE M hM i = a then (1:ℂ) else 0 by
    rw [← diagonal_smul]; rfl]
  rw [mul_smul_comm, smul_mul_assoc]

set_option maxHeartbeats 1000000 in
/-- `exp(-β(A+B)) = exp(-βA) exp(-βB)` for commuting Hermitian matrices -/
theorem gexp_add {A B : Matrix n n ℂ} (hA : Herm A) (hB : Herm B) (hc : A * B = B * A) (β : ℝ) :
    gexp β (A + B) = gexp β A * gexp β B := by
  have hAB : Herm (A + B) := hA.add hB
  have cAB : ∀ b, A * spj B b = spj B b * A := fun b => (fcal_comm hB _ hc.symm).symm
  have key : ∀ a b, gexp β (A + B) * (spj A a * spj B b) = gexp β A * gexp β B * (spj A a * spj B b) := by
    intro a b
    have cPR : spj A a * spj B b = spj B b * spj A a := fcal_comm hA _ (cAB b)
    have hBA : B * (spj A a * spj B b) = (b:ℂ) • (spj A a * spj B b) := by
      rw [cPR, ← mul_assoc, spj_mul hB, smul_mul_assoc]
    have h1 : (A + B) * (spj A a * spj B b) = ((a + b : ℝ):ℂ) • (spj A a * spj B b) := by
      rw [add_mul, hBA, ← mul_assoc, spj_mul hA, smul_mul_assoc, ← add_smul]; push_cast; rfl
    have h2 := fcal_eig hAB (fun x => (Real.exp (-β * x) : ℂ)) _ _ h1
    have h3 := fcal_eig hB (fun x => (Real.exp (-β * x) : ℂ)) _ _ hBA
    have h4 := fcal_eig hA (fun x => (Real.exp (-β * x) : ℂ)) (spj A a * spj B b) a (by rw [← mul_assoc, spj_mul hA, smul_mul_assoc])
    unfold gexp
    beta_reduce at h2 h3 h4
    rw [h2, mul_assoc, h3, mul_smul_comm, h4, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show -β * (a + b) = -β * b + -β * a by ring]
  have one : (1 : Matrix n n ℂ) = ∑ a ∈ Finset.univ.image (eE A hA), ∑ b ∈ Finset.univ.image (eE B hB), spj A a * spj B b := by
    simp only [← Finset.mul_sum]; rw [spj_sum hB]; simp only [mul_one]; exact (spj_sum hA).symm
  calc gexp β (A + B) = gexp β (A + B) * 1 := (mul_one _).symm
    _ = gexp β A * gexp β B * 1 := by rw [one]; simp only [Finset.mul_sum, key]
    _ = _ := mul_one _

lemma fcal_diag (d : n → ℝ) (f : ℝ → ℂ) : fcal (diagonal fun i => (d i : ℂ)) f = diagonal fun i => f (d i) := by
  have hD := herm_diag d
  have : ∀ i, fcal (diagonal fun i => (d i : ℂ)) f * diagonal (fun j => if j = i then 1 else 0) = f (d i) • diagonal (fun j => if j = i then 1 else 0) := by
    intro i
    refine fcal_eig hD f _ (d i) ?_
    rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; funext j; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs with h
    · rw [h]
    · simp
  have one : (1 : Matrix n n ℂ) = ∑ i, diagonal (fun j => if j = i then 1 else 0) := by
    ext a b; rw [Finset.sum_apply, Finset.sum_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  calc _ = fcal (diagonal fun i => (d i : ℂ)) f * 1 := (mul_one _).symm
    _ = ∑ i, f (d i) • diagonal (fun j => if j = i then 1 else 0) := by rw [one, Finset.mul_sum]; simp only [this]
    _ = _ := by
      ext a b; rw [Finset.sum_apply, Finset.sum_apply]
      by_cases h : a = b
      · subst h; simp
      · simp [h]

/-- diagonal weight `⟨s|e^{-βH}|s⟩` -/
def dw (β : ℝ) (H : Matrix n n ℂ) (s : n) : ℝ := (gexp β H s s).re
lemma gexp_diag {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (s : n) :
    gexp β H s s = (dw β H s : ℂ) ∧ 0 < dw β H s := by
  have h : gexp β H s s = ((∑ i, Real.exp (-β * eE H hH i) * ‖eU H hH s i‖^2 : ℝ) : ℂ) := by
    unfold gexp; rw [fcal_def hH, mul_apply]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    have := Complex.mul_conj (eU H hH s i); rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this; rw [← this]; simp only [starRingEnd_apply]; ring
  have h1 : ∑ i, ‖eU H hH s i‖^2 = 1 := by
    have := congrFun (congrFun (eU_mul H hH) s) s
    rw [mul_apply, one_apply_eq] at this
    apply Complex.ofReal_injective; push_cast; rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.mul_conj (eU H hH s i); rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this; rw [← this]; rfl
  have hd : dw β H s = ∑ i, Real.exp (-β * eE H hH i) * ‖eU H hH s i‖^2 := by unfold dw; rw [h, Complex.ofReal_re]
  refine ⟨by rw [hd]; exact h, ?_⟩
  rw [hd]
  obtain ⟨i, hi⟩ : ∃ i, ‖eU H hH s i‖^2 ≠ 0 := by
    by_contra hcon; push_neg at hcon; rw [Finset.sum_eq_zero fun i _ => hcon i] at h1; norm_num at h1
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ _, mul_pos (Real.exp_pos _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi))⟩

/-- trace with a conserved diagonal charge: `Tr e^{-β(H-μQ)} diag(g) = ∑ w_s e^{βμ q_s} g_s` -/
theorem charge_trace {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    (β μ : ℝ) (g : n → ℝ) :
    (gexp β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ)) * diagonal fun s => (g s : ℂ)).trace
      = ((∑ s, dw β H s * Real.exp (β * μ * q s) * g s : ℝ) : ℂ) := by
  have e : -((μ:ℂ) • diagonal fun s => (q s : ℂ)) = diagonal fun s => ((-(μ * q s) : ℝ) : ℂ) := by
    ext a b; by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hc' : H * (-((μ:ℂ) • diagonal fun s => (q s : ℂ))) = (-((μ:ℂ) • diagonal fun s => (q s : ℂ))) * H := by
    rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hc]
  rw [sub_eq_add_neg, gexp_add hH (by rw [e]; exact herm_diag _) hc', e]
  unfold gexp at *
  rw [fcal_diag, mul_assoc, diagonal_mul_diagonal, trace]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [diag_apply, mul_diagonal]
  have := (gexp_diag hH β s).1; unfold gexp at this
  rw [this, show -β * -(μ * q s) = β * μ * q s by ring]; push_cast; ring

variable [Nonempty n]
lemma charge_pf {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    (β μ : ℝ) : pf β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ)) = ∑ s, dw β H s * Real.exp (β * μ * q s) := by
  have := charge_trace hH q hc β μ (fun _ => 1)
  simp only [Complex.ofReal_one, mul_one] at this
  rw [show (diagonal fun _ : n => (1:ℂ)) = 1 from diagonal_one, mul_one] at this
  unfold pf; rw [this, Complex.ofReal_re]
lemma charge_gib {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    (β μ : ℝ) (g : n → ℝ) : (gib β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ)) (diagonal fun s => (g s : ℂ))).re
      = (∑ s, dw β H s * Real.exp (β * μ * q s) * g s) / ∑ s, dw β H s * Real.exp (β * μ * q s) := by
  unfold gib; rw [charge_trace hH q hc, charge_pf hH q hc, ← Complex.ofReal_div, Complex.ofReal_re]

/-- tangent (Gibbs-Bogoliubov) inequality: `log Z(μ+v) - log Z(μ) ≥ βv⟨Q⟩_μ`; this is all that is used of convexity. -/
theorem tangent {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    (β μ v : ℝ) :
    β * v * (gib β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ)) (diagonal fun s => (q s : ℂ))).re ≤
      Real.log (pf β (H - ((μ+v : ℝ):ℂ) • diagonal fun s => (q s : ℂ))) - Real.log (pf β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ))) := by
  rw [charge_gib hH q hc, charge_pf hH q hc, charge_pf hH q hc]
  set w : n → ℝ := fun s => dw β H s * Real.exp (β * μ * q s)
  have wpos : ∀ s, 0 < w s := fun s => mul_pos (gexp_diag hH β s).2 (Real.exp_pos _)
  have Wpos : 0 < ∑ s, w s := Finset.sum_pos (fun s _ => wpos s) Finset.univ_nonempty
  have e : ∀ s, dw β H s * Real.exp (β * (μ + v) * q s) = w s * Real.exp (β * v * q s) := by
    intro s; simp only [w]; rw [mul_assoc (dw β H s), ← Real.exp_add]; congr 2; ring
  simp only [e]
  set m := (∑ s, w s * q s) / ∑ s, w s
  have hm : ∑ s, w s * q s = m * ∑ s, w s := by simp only [m]; field_simp
  have jens : Real.exp (β * v * m) * ∑ s, w s ≤ ∑ s, w s * Real.exp (β * v * q s) := by
    have pt : ∀ s, w s * (Real.exp (β * v * m) * (1 + β * v * (q s - m))) ≤ w s * Real.exp (β * v * q s) := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (wpos s).le
      have h1 := Real.add_one_le_exp (β * v * (q s - m))
      calc _ ≤ Real.exp (β * v * m) * Real.exp (β * v * (q s - m)) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun s _ => pt s)
    have : ∀ s, w s * (Real.exp (β * v * m) * (1 + β * v * (q s - m)))
        = Real.exp (β * v * m) * (1 - β * v * m) * w s + Real.exp (β * v * m) * (β * v) * (w s * q s) := fun s => by ring
    simp only [this]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm]; ring
  have := Real.log_le_log (by positivity) jens
  rw [Real.log_mul (Real.exp_pos _).ne' Wpos.ne', Real.log_exp] at this
  linarith

/-- continuity of `⟨Q⟩_μ` in `μ` -/
lemma charge_cont {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    (β : ℝ) : Continuous fun μ : ℝ => (gib β (H - (μ:ℂ) • diagonal fun s => (q s : ℂ)) (diagonal fun s => (q s : ℂ))).re := by
  simp only [charge_gib hH q hc]
  refine Continuous.div (by fun_prop) (by fun_prop) fun μ => ?_
  exact (Finset.sum_pos (fun s _ => mul_pos (gexp_diag hH β s).2 (Real.exp_pos _)) Finset.univ_nonempty).ne'

/-- Chernoff step of H.14, for one sign: if `Z(u) ≤ (1+δ) Z(0)` then `Pr(S ≥ m) ≤ (1+δ)e^{-βum}`. -/
theorem chernoff {H : Matrix n n ℂ} (hH : Herm H) (q : n → ℝ) (hc : H * diagonal (fun s => (q s : ℂ)) = diagonal (fun s => (q s : ℂ)) * H)
    {β u δ m : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hZ : pf β (H - (u:ℂ) • diagonal fun s => (q s : ℂ)) ≤ (1 + δ) * pf β H) :
    (gib β H (diagonal fun s => ((if m ≤ q s then 1 else 0 : ℝ) : ℂ))).re ≤ (1 + δ) * Real.exp (-(β * u * m)) := by
  have h0 : H = H - ((0:ℝ):ℂ) • diagonal fun s => (q s : ℂ) := by simp
  have hZp := pf_pos hH β
  have hZ0 : pf β H = ∑ s, dw β H s := by conv_lhs => rw [h0]; rw [charge_pf hH q hc]; simp
  have hg : (gib β H (diagonal fun s => ((if m ≤ q s then 1 else 0 : ℝ) : ℂ))).re = (∑ s, dw β H s * (if m ≤ q s then 1 else 0)) / pf β H := by
    conv_lhs => rw [h0]
    rw [charge_gib hH q hc, hZ0]; simp
  rw [hg, div_le_iff₀ hZp]
  rw [charge_pf hH q hc] at hZ
  have : (∑ s, dw β H s * (if m ≤ q s then 1 else 0)) ≤ Real.exp (-(β * u * m)) * ∑ s, dw β H s * Real.exp (β * u * q s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hw := (gexp_diag hH β s).2
    have e : Real.exp (-(β*u*m)) * (dw β H s * Real.exp (β * u * q s)) = dw β H s * Real.exp (β * u * (q s - m)) := by
      rw [show β * u * (q s - m) = -(β*u*m) + β * u * q s by ring, Real.exp_add]; ring
    rw [e]; refine mul_le_mul_of_nonneg_left ?_ hw.le
    split_ifs with h
    · exact Real.one_le_exp (by have := sub_nonneg.mpr h; positivity)
    · exact (Real.exp_pos _).le
  calc _ ≤ _ := this
    _ ≤ Real.exp (-(β * u * m)) * ((1 + δ) * pf β H) := mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
    _ = _ := by ring
end Comm

/-! ## Named facts about the concrete matrices used below -/
/-- conservation: `Ĥ` commutes with `Q` and `S` (Part A, all letters conserve both spin counts) -/
def Conserve (D : Local) : Prop := ∀ (L : ℕ) (_ : NeZero L) (ε : ℝ), Hhat D L ε * Qop L = Qop L * Hhat D L ε ∧
  Hhat D L ε * Sop L = Sop L * Hhat D L ε

/-! ## H.14 -/
/-- output of the path argument in H.14: `Z(u)/Z(0) = 1 + o(1)` at `u = ±u_*` -/
def SpinRatio (D : Local) (μs ε1 : ℝ) : Prop :=
  ∀ δ > 0, ∃ L1 : ℕ, ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β, Allowed D.τ L β →
    Nn L ≤ β → β ≤ (Nn L)^4 → ∀ μ, |μ| ≤ μs → ∀ u, (u = uStar D ε ∨ u = -uStar D ε) →
      pf β (Hmu D L ε μ - (u:ℂ) • Sop L) ≤ (1 + δ) * pf β (Hmu D L ε μ)

theorem H_14_of (D : Local) (hg : 0 ≤ D.g) {μs ε1 : ℝ} (hcons : Conserve D) (h : SpinRatio D μs ε1) : H_14 D μs ε1 := by
  intro δ hδ
  obtain ⟨L1, H⟩ := h δ hδ
  refine ⟨L1, fun ε h0 hl L nz hev hL β hA hb1 hb2 μ hμ m hm => ?_⟩
  have hNp : 0 < Nn L := by unfold Nn; have := Lpos (L := L); positivity
  have hβ : 0 < β := by linarith
  have hH := Hmu_herm D L ε μ
  have hu : 0 ≤ uStar D ε := by unfold uStar; positivity
  have hcS : Hmu D L ε μ * Sop L = Sop L * Hmu D L ε μ := by
    unfold Hmu; rw [sub_mul, mul_sub, (hcons L nz ε).2, smul_mul_assoc, mul_smul_comm]
    congr 2; unfold Qop Sop; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
  have p1 := chernoff hH (spinS L) hcS (m := m) hβ hu (H ε h0 hl L nz hev hL β hA hb1 hb2 μ hμ _ (Or.inl rfl))
  have hneg : diagonal (fun s => ((-spinS L s : ℝ) : ℂ)) = -Sop L := by
    unfold Sop; ext a b; by_cases h : a = b
    · subst h; simp
    · simp [h]
  have p2 := chernoff hH (fun s => -spinS L s) (by rw [hneg, mul_neg, neg_mul, hcS]) (m := m) (δ := δ) hβ hu (by
    have := H ε h0 hl L nz hev hL β hA hb1 hb2 μ hμ _ (Or.inr rfl)
    rw [hneg, smul_neg, ← neg_smul]; push_cast at this; exact this)
  have h0' : Hmu D L ε μ = Hmu D L ε μ - ((0:ℝ):ℂ) • diagonal fun s => (spinS L s : ℂ) := by simp
  unfold PrS
  have cast : (diagonal fun s => if (m:ℝ) ≤ |spinS L s| then (1:ℂ) else 0) = diagonal fun s => ((if (m:ℝ) ≤ |spinS L s| then 1 else 0 : ℝ) : ℂ) := by
    congr 1; funext s; split_ifs <;> simp
  rw [cast]
  have union : ∀ s, (if (m:ℝ) ≤ |spinS L s| then (1:ℝ) else 0) ≤ (if (m:ℝ) ≤ spinS L s then 1 else 0) + if (m:ℝ) ≤ -spinS L s then 1 else 0 := by
    intro s; by_cases h : (m:ℝ) ≤ |spinS L s|
    · rw [if_pos h]
      rcases le_abs.mp h with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_neg h]; split_ifs <;> norm_num
  have g3 : ∀ g : Fock L → ℝ, (gib β (Hmu D L ε μ) (diagonal fun s => (g s : ℂ))).re = (∑ s, dw β (Hmu D L ε μ) s * g s) / ∑ s, dw β (Hmu D L ε μ) s := by
    intro g; conv_lhs => rw [h0']
    rw [charge_gib hH (spinS L) hcS]; simp
  rw [g3] at p1 p2 ⊢
  have Wp : 0 < ∑ s, dw β (Hmu D L ε μ) s := Finset.sum_pos (fun s _ => (gexp_diag hH β s).2) Finset.univ_nonempty
  have hsum : (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ |spinS L s| then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s
      ≤ (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ spinS L s then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s
        + (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ -spinS L s then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) Wp.le
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (union s) (gexp_diag hH β s).2.le
  linarith

/-! ## H.21 -/
lemma gs_ge_of {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} {m : ℝ} (hH : Herm H)
    (h : ∀ v : Vec n, ‖v‖ = 1 → m ≤ (ev v H).re) : m ≤ gs H :=
  le_csInf ⟨_, eV H hH (Classical.arbitrary n), eV_norm H hH _, rfl⟩ (by rintro r ⟨v, hv, rfl⟩; exact h v hv)

/-- `-min H ≤ Π ≤ -min H + 8N/β` -/
lemma PiF_bounds (D : Local) (L : ℕ) [NeZero L] (ε μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    -gs (Hmu D L ε μ) ≤ PiF D ε β L μ ∧ PiF D ε β L μ ≤ -gs (Hmu D L ε μ) + 8 * Nn L / β := by
  have hH := Hmu_herm D L ε μ
  constructor
  · have := gs_ge_of hH (m := -(PiF D ε β L μ)) fun v hv => by
      have := lower_of_pf hH hβ v; rw [hv] at this; simpa [PiF] using this
    linarith
  · have h2 := pf_le_of_lower hH hβ.le (form_ge_gs (Hmu D L ε μ))
    rw [card_fock] at h2
    have := Real.log_le_log (pf_pos hH β) h2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at this
    have e : ((L^2 : ℕ) : ℝ) = Nn L := by unfold Nn; push_cast; rfl
    have hN : 0 ≤ Nn L := by unfold Nn; positivity
    have hlog : Real.log 256 ≤ 8 := by
      have h256 : (256:ℝ) = 2^8 := by norm_num
      rw [h256, Real.log_pow]; have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
    rw [e] at this
    unfold PiF
    rw [inv_mul_le_iff₀ hβ, mul_add, mul_div_cancel₀ _ hβ.ne']
    nlinarith [mul_le_mul_of_nonneg_left hlog hN]

set_option maxHeartbeats 2000000 in
/-- **Theorem H.21** from H.3, H.18, H.19, H.20 and conservation of charge.  `ε3 = min(ε18, ε19/2, ε3', c₂μ_*²/(16C₃))`. -/
theorem H_21_of (D : Local) {C3 ε3' C1 C18 cm ε18 C19 ε19 c2 C20 μs c Cβ : ℝ} {L19 L20 : ℕ}
    (hcons : Conserve D) (hc : 0 < c) (hμs : 0 < μs ∧ μs ≤ 1) (hC : 0 < C3 ∧ 0 ≤ C18 ∧ 0 ≤ C19 ∧ 0 ≤ C20)
    (hC1 : C19 / c ≤ C1) (h3 : H_3 D C3 ε3') (h18 : H_18 D ε18 (mOrd / 8) C1 C18 cm)
    (h19 : H_19 D C19 μs ε19 c Cβ L19) (h20 : H_20 c2 C20 L20) :
    ∃ L3 : ℕ, H_21 D (2 * C19 / c + C18 * (1 + C19^2)) μs (min ε18 (min (ε19/2) (min ε3' (c2 * μs^2 / (16 * C3))))) c Cβ L3 := by
  obtain ⟨hcm, h18⟩ := h18
  obtain ⟨hc2, h20⟩ := h20
  obtain ⟨c31, c181, c191, c201⟩ := hC
  set μ1 := μs / 2 with hμ1
  have hμ1p : 0 < μ1 := by linarith [hμs.1]
  refine ⟨L19 + L20 + 4 + ⌈C19 / cm⌉₊ + ⌈(C20 + 8 / c) / (c2 * μ1^2 / 2)⌉₊ + 1, ?_⟩
  intro ε h0 hl L nz hev hL β hA hB
  simp only [le_min_iff] at hl
  obtain ⟨l1, l2, l3, l4⟩ := hl
  have hεp : ε < ε19 := by linarith
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hNL : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have hN : 0 < Nn L := by linarith
  have hN1 : 1 ≤ Nn L := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hB.1
  have hNβ : Nn L / β ≤ 1 / (c * Nn L) := by
    rw [div_le_div_iff₀ hβ (by positivity)]
    have : c * (Nn L)^2 * 1 ≤ c * (Nn L)^2 * Nn L := mul_le_mul_of_nonneg_left hN1 (by positivity)
    nlinarith [hB.1]
  have hNβ' : Nn L / β ≤ 1 / c := hNβ.trans (one_div_le_one_div_of_le hc (by nlinarith))
  -- gradient of the pressure at ±μ1
  have hHh : Herm (Hhat D L ε) := by have := Hmu_herm D L ε 0; unfold Hmu at this; simpa using this
  have hcQ := (hcons L nz ε).1
  have tan := fun μ v => tangent hHh (qtot L) hcQ β μ v
  let Qm : ℝ → ℝ := fun μ => (gib β (Hmu D L ε μ) (Qop L)).re
  have tan' : ∀ μ v, v * Qm μ ≤ PiF D ε β L (μ + v) - PiF D ε β L μ := by
    intro μ v
    have := mul_le_mul_of_nonneg_left (tan μ v) (inv_pos.mpr hβ).le
    unfold PiF; rw [← mul_sub]; refine le_trans (le_of_eq ?_) this
    simp only [Qm]; unfold Hmu Qop; field_simp
  have pib := fun μ => PiF_bounds D L ε μ hβ
  have gap : ∀ μ, |μ| = μ1 → PiF D ε β L μ - PiF D ε β L 0 > μ * Nn L / 2 := by
    intro μ hμ
    have hμ' : |μ| ≤ 1 := by rw [hμ]; linarith [hμs.2]
    have a := (h3 ε h0 l3 L nz hev (by omega) μ hμ').2.1
    have b := (h3 ε h0 l3 L nz hev (by omega) 0 (by simp)).2.1
    have g := h20 L nz hev (by omega) μ hμ'
    have a' := (abs_le.mp a).2; have b' := (abs_le.mp b).1
    have p1 := (pib μ).1; have p2 := (pib 0).2
    have hsq : μ^2 = μ1^2 := by rw [← sq_abs, hμ]
    rw [hsq] at g
    have e1 : 2 * (C3 * ε * Nn L) ≤ c2 * μ1^2 / 2 * Nn L := by
      have : 2 * (C3 * ε) ≤ c2 * μ1^2 / 2 := by
        rw [le_div_iff₀ (by positivity)] at l4; rw [hμ1]; nlinarith
      nlinarith
    have e2 : (C20 + 8 / c) < c2 * μ1^2 / 2 * Nn L := by
      have h1 : (C20 + 8 / c) / (c2 * μ1^2 / 2) ≤ (⌈(C20 + 8 / c) / (c2 * μ1^2 / 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(C20 + 8 / c) / (c2 * μ1^2 / 2)⌉₊ : ℝ)) < L := by exact_mod_cast (by omega)
      have := (h1.trans_lt h2).trans_le hNL
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    have e3 : 8 * Nn L / β ≤ 8 / c := by
      have := mul_le_mul_of_nonneg_left hNβ' (show (0:ℝ) ≤ 8 by norm_num)
      calc _ = 8 * (Nn L / β) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  have up : Nn L / 2 < Qm μ1 := by
    have h1 := gap μ1 (abs_of_pos hμ1p)
    have h2 := tan' μ1 (-μ1)
    rw [add_neg_cancel] at h2
    have : μ1 * (Nn L / 2) < μ1 * Qm μ1 := by linarith
    exact lt_of_mul_lt_mul_left this hμ1p.le
  have dn : Qm (-μ1) < Nn L / 2 := by
    have h1 := gap (-μ1) (by rw [abs_neg, abs_of_pos hμ1p])
    have h2 := tan' (-μ1) μ1
    rw [neg_add_cancel] at h2
    have : μ1 * Qm (-μ1) < μ1 * (Nn L / 2) := by linarith
    exact lt_of_mul_lt_mul_left this hμ1p.le
  have cont : Continuous Qm := charge_cont hHh (qtot L) hcQ β
  obtain ⟨μL, hmem, hQ⟩ := intermediate_value_Icc (by linarith : -μ1 ≤ μ1) cont.continuousOn ⟨dn.le, up.le⟩
  have hμL : |μL| ≤ μ1 := abs_le.mpr hmem
  have hμL' : |μL| < μs := by linarith
  refine ⟨μL, hμL', ?_⟩
  -- matched trial
  obtain ⟨ψ, E, a, hψ, heig, hcnt, -, hQa, hE, hP⟩ := h19 ε h0 hεp L nz hev (by omega) β hA (Or.inr hB) μL hμL'.le
  change |((a:ℝ) - Nn L) - Qm μL| ≤ C19 at hQa
  rw [hQ] at hQa
  have hE1 : C19 * Nn L / β ≤ C19 / (c * Nn L) := by
    have := mul_le_mul_of_nonneg_left hNβ c191
    calc _ = C19 * (Nn L / β) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hE2 : C19 / (c * Nn L) ≤ C19 / c := div_le_div_of_nonneg_left c191 hc (by nlinarith)
  obtain ⟨ζ, hζ⟩ := h18 ε h0 l1 L nz hev (by omega) μL (by linarith [hμs.2]) ψ E a a hψ heig hcnt (by linarith) hP
  obtain ⟨M, hM⟩ := hev
  set r : ℤ := 6 * (M:ℤ)^2 - a with hr
  have hNM : Nn L = 4 * (M:ℝ)^2 := by unfold Nn; rw [hM]; push_cast; ring
  have hrR : (r:ℝ) = Nn L / 2 - ((a:ℝ) - Nn L) := by rw [hr, hNM]; push_cast; ring
  have hrC : |(r:ℝ)| ≤ C19 := by rw [hrR, abs_sub_comm]; exact hQa
  have hrm : |(r:ℝ)| ≤ cm * Nn L := by
    have h1 : C19 / cm ≤ (⌈C19 / cm⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈C19 / cm⌉₊ : ℝ) ≤ L := by exact_mod_cast (by omega)
    have := (h1.trans h2).trans hNL
    rw [div_le_iff₀ hcm] at this; linarith
  obtain ⟨z1, z2, z3, z4, -⟩ := hζ r hrm
  have hsec : Sector L (ζ r) := by
    intro s hs
    obtain ⟨x1, x2⟩ := z2 s hs
    have hra : a + r = 6 * (M:ℤ)^2 := by rw [hr]; ring
    rw [hra] at x1 x2
    have hL2 : L^2 = 4 * M^2 := by rw [hM]; ring
    constructor
    · rw [hL2]; have : (cnt nup s : ℤ) = ((6 * M^2 : ℕ) : ℤ) := by rw [x1]; push_cast; ring
      have := Int.ofNat.inj this; omega
    · rw [hL2]; have : (cnt ndn s : ℤ) = ((6 * M^2 : ℕ) : ℤ) := by rw [x2]; push_cast; ring
      have := Int.ofNat.inj this; omega
  set H := Hmu D L ε μL
  have hbdd : BddBelow {r | ∃ v : Vec (Fock L), ‖v‖ = 1 ∧ Sector L v ∧ r = (ev v H).re} :=
    ⟨gs H, by rintro r ⟨v, hv, -, rfl⟩; exact gs_le H v hv⟩
  have s1 : secMin L H ≤ (ev (ζ r) H).re := csInf_le hbdd ⟨ζ r, z1, hsec, rfl⟩
  have s2 : gs H ≤ secMin L H := le_csInf ⟨_, ζ r, z1, hsec, rfl⟩ (by rintro r ⟨v, hv, -, rfl⟩; exact gs_le H v hv)
  refine ⟨by linarith, ?_⟩
  have r2 : (r:ℝ)^2 ≤ C19^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrC 2
  have t1 : C18 * (1 + (r:ℝ)^2) / Nn L ≤ C18 * (1 + C19^2) / Nn L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) c181) hN.le
  have t2 : (2 * C19 / c + C18 * (1 + C19^2)) / Nn L = 2 * (C19 / (c * Nn L)) + C18 * (1 + C19^2) / Nn L := by field_simp
  rw [t2]; linarith

/-! ## H.18 and H.16: elementary steps -/
/-- Ladder: second differences at most `K/N` give `|e_r - e_0 - r(e_1-e_0)| ≤ K r²/N` -/
theorem ladder {e : ℕ → ℝ} {k : ℝ} (hk : 0 ≤ k) {M : ℕ} (h : ∀ r, r + 1 ≤ M → |e (r+2) + e r - 2 * e (r+1)| ≤ k) :
    ∀ r, r ≤ M + 1 → |e r - e 0 - r * (e 1 - e 0)| ≤ k * r^2 := by
  have d : ∀ r, r ≤ M → |(e (r+1) - e r) - (e 1 - e 0)| ≤ k * r := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have a := abs_le.mp (ih (by omega)); have b := abs_le.mp (h r hr)
      push_cast; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have a := abs_le.mp (ih (by omega)); have b := abs_le.mp (d r (by omega))
    have : k * r ≤ k * (2 * r + 1) := mul_le_mul_of_nonneg_left (by have : (0:ℝ) ≤ r := Nat.cast_nonneg r; linarith) hk
    push_cast; rw [abs_le]; constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- (H45), algebraic part -/
theorem H45_identity {n : Type*} [Fintype n] [DecidableEq n] (K V : Matrix n n ℂ) (ζ : Vec n)
    (h1 : act (Vᴴ * V) ζ = ζ) (h2 : act (V * Vᴴ) ζ = ζ) :
    ev (act Vᴴ ζ) K + ev (act V ζ) K - 2 * ev ζ K = ev ζ (brk Vᴴ (brk K V)) := by
  have a1 : ev (act Vᴴ ζ) K = inner ℂ ζ (act (V * K * Vᴴ) ζ) := by
    unfold ev; rw [inner_act_left, conjTranspose_conjTranspose, ← act_mul, ← act_mul, mul_assoc]
  have a2 : ev (act V ζ) K = inner ℂ ζ (act (Vᴴ * K * V) ζ) := by
    unfold ev; rw [inner_act_left, ← act_mul, ← act_mul, mul_assoc]
  have a3 : inner ℂ ζ (act ((Vᴴ * V) * K) ζ) = ev ζ K := by
    rw [act_mul, ← inner_act, conjTranspose_mul, conjTranspose_conjTranspose, h1]; rfl
  have a4 : inner ℂ ζ (act (K * (V * Vᴴ)) ζ) = ev ζ K := by rw [act_mul, h2]; rfl
  have e : brk Vᴴ (brk K V) = Vᴴ * K * V - (Vᴴ * V) * K - K * (V * Vᴴ) + V * K * Vᴴ := by unfold brk; noncomm_ring
  have e3 : ev ζ (brk Vᴴ (brk K V)) = inner ℂ ζ (act (Vᴴ * K * V) ζ) - ev ζ K - ev ζ K + inner ℂ ζ (act (V * K * Vᴴ) ζ) := by
    rw [e]; unfold ev at a3 a4 ⊢
    rw [act_add, act_sub, act_sub, inner_add_right, inner_sub_right, inner_sub_right, a3, a4]
  rw [e3, a1, a2]; ring

/-- closing of H.16: `G ≤ C(1+G)^{3/4} + C` bounds `G` by a number depending on `C` only -/
theorem close_G {C G : ℝ} (hC : 1 ≤ C) (hG : 0 ≤ G) (h : G ≤ C * (1 + G)^((3:ℝ)/4) + C) : G ≤ (3 * C)^4 := by
  set y := (1 + G)^((1:ℝ)/4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have y4 : y^4 = 1 + G := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have y3 : y^3 = (1 + G)^((3:ℝ)/4) := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [← y3] at h
  have hy3 : 1 ≤ y^3 := one_le_pow₀ hy1
  have h1 : y * y^3 ≤ (3 * C) * y^3 := by
    have e : y * y^3 = 1 + G := by rw [← y4]; ring
    rw [e]; nlinarith
  have h2 := le_of_mul_le_mul_right h1 (by linarith)
  have := pow_le_pow_left₀ (by linarith) h2 4
  rw [y4] at this; linarith

/-- Scaling: `𝒩` is closed under real multiples of its members `g(P)`.  Hence a bound of type H.4/H.5 whose constant does
not see `g` forces every such bracket expectation to vanish. -/
theorem scaling {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : Herm P) (T : Matrix n n ℂ → ℂ)
    (hT : ∀ (c : ℝ) A, T ((c:ℂ) • A) = (c:ℂ) * T A) (B : ℝ)
    (h : ∀ g : ℝ → ℝ, SmoothCpt g → ‖T (fcal P fun t => (g t : ℂ))‖ ≤ B) :
    ∀ g : ℝ → ℝ, SmoothCpt g → T (fcal P fun t => (g t : ℂ)) = 0 := by
  intro g hg
  by_contra hne
  have hpos : 0 < ‖T (fcal P fun t => (g t : ℂ))‖ := norm_pos_iff.mpr hne
  set c := (|B| + 1) / ‖T (fcal P fun t => (g t : ℂ))‖
  have hs : SmoothCpt fun t => c * g t := ⟨contDiff_const.mul hg.1, hg.2.mul_left⟩
  have e : (fcal P fun t => ((c * g t : ℝ) : ℂ)) = (c:ℂ) • fcal P fun t => (g t : ℂ) := by
    rw [fcal_def hP, fcal_def hP]
    rw [show (diagonal fun i => ((c * g (eE P hP i) : ℝ) : ℂ)) = (c:ℂ) • diagonal fun i => (g (eE P hP i) : ℂ) by
      rw [← diagonal_smul]; congr 1; funext i; simp]
    rw [mul_smul_comm, smul_mul_assoc]
  have := h _ hs
  rw [e, hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  have e2 : c * ‖T (fcal P fun t => (g t : ℂ))‖ = |B| + 1 := by simp only [c]; field_simp
  rw [e2] at this; linarith [le_abs_self B]

/-- Corollary H.22(a) from H.1, if some allowed `β ≍ N³` exists at `L`; same computation as I.4. -/
theorem H_22a_of (D : Local) (hτ : 0 < D.τ) {CT μs ε1 c Cβ : ℝ} {L1 : ℕ} (hc : 0 < c) (hcC : c < Cβ) (hμs : μs ≤ 1)
    (h1 : H_1 D CT μs ε1 c Cβ L1) : ∃ L2, H_22a D (CT + 1) μs ε1 L2 := by
  refine ⟨L1 + 1 + ⌈2 * D.τ / (Cβ - c)⌉₊ + (⌈16 / c⌉₊ + 1), ?_⟩
  intro ε h0 hl L nz hev hL μ hμ j v
  have hT : HT1at D CT c Cβ ε μ L := by
    obtain ⟨β, hA, hB⟩ := exists_beta D hτ hc hcC L (by omega)
    exact ⟨β, hA, hB, fun j => h1 ε h0 hl L nz hev (by omega) β hA (Or.inr hB) μ hμ j _ (Or.inl rfl)⟩
  have h5 := I_4_of D (CT := CT) (Cβ := Cβ) hc ε h0 L nz hev (by omega) μ hT j v
  have hs : two (Hmu D L ε μ - (gs (Hmu D L ε μ) : ℂ) • 1) = two (Hmu D L ε μ) - ((2 * gs (Hmu D L ε μ) : ℝ) : ℂ) • 1 := by
    simp only [two, l1, l2]
    rw [show (Hmu D L ε μ - (gs (Hmu D L ε μ) : ℂ) • (1 : FOp L)) ⊗ₖ (1 : FOp L) = Hmu D L ε μ ⊗ₖ 1 - (gs (Hmu D L ε μ) : ℂ) • 1 by
        rw [sub_eq_add_neg, add_kronecker, ← neg_smul, smul_kronecker, one_kronecker_one, neg_smul, ← sub_eq_add_neg],
      show (1 : FOp L) ⊗ₖ (Hmu D L ε μ - (gs (Hmu D L ε μ) : ℂ) • (1 : FOp L)) = 1 ⊗ₖ Hmu D L ε μ - (gs (Hmu D L ε μ) : ℂ) • 1 by
        rw [sub_eq_add_neg, kronecker_add, ← neg_smul, kronecker_smul, one_kronecker_one, neg_smul, ← sub_eq_add_neg]]
    rw [show ((2 * gs (Hmu D L ε μ) : ℝ) : ℂ) = (gs (Hmu D L ε μ) : ℂ) + gs (Hmu D L ε μ) by push_cast; ring, add_smul]; abel
  rw [hs] at h5; exact h5

#print axioms H_14_of
#print axioms H_21_of
#print axioms H_22a_of
#print axioms ladder
#print axioms H45_identity
#print axioms close_G
#print axioms scaling
end FH.HI
