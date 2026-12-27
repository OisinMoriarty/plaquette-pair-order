/-
FH.HX_Pol: the polar ladder of Lemma H.18 in abstract form (`polLad`).  The range of `P` along the ladder is followed by the decay of `(1-P)^k`
in place of the quantum numbers `J, m`; the slope is not needed: `e_r + e_{-r} - 2e_0 ≤ C r²/N` and `e_{-r} ≥ 0` give (H44).
-/
import FH.HX_H5
import FH.HX_Bump
import FH.HX_Pos

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section G
variable {n : Type} [Fintype n] [DecidableEq n]
/-- if `x α^k ≤ c β^k` for all `k` and `β < α` then `x ≤ 0` -/
lemma pw0 {x c α β : ℝ} (hb : 0 ≤ β) (h : β < α) (hx : ∀ k : ℕ, x * α^k ≤ c * β^k) : x ≤ 0 := by
  have a0 : 0 < α := lt_of_le_of_lt hb h
  have t : Tendsto (fun k : ℕ => c * (β/α)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb a0.le) ((div_lt_one a0).mpr h)).const_mul c
  refine ge_of_tendsto' t fun k => ?_
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos a0 k)]; exact hx k
/-- `ζ` lies where `P ≥ a` -/
def Rg (P : Matrix n n ℂ) (a : ℝ) (v : Vec n) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, ‖act ((1 - P)^k) v‖ ≤ c * (1 - a)^k
variable {P : Matrix n n ℂ}
lemma Rg.sub {a : ℝ} {v w : Vec n} (h : Rg P a v) (h' : Rg P a w) : Rg P a (v - w) := by
  obtain ⟨c, c0, h⟩ := h; obtain ⟨d, d0, h'⟩ := h'
  refine ⟨c + d, by positivity, fun k => ?_⟩
  have : act ((1 - P)^k) (v - w) = act ((1-P)^k) v - act ((1-P)^k) w := by simp [act]
  rw [this, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h k) (h' k))
lemma Rg.mono {a b : ℝ} {v : Vec n} (h : Rg P a v) (hb : b ≤ a) (ha : a ≤ 1) : Rg P b v := by
  obtain ⟨c, c0, h⟩ := h
  exact ⟨c, c0, fun k => (h k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) c0)⟩
lemma Rg.smul {a : ℝ} {v : Vec n} (h : Rg P a v) (z : ℂ) : Rg P a (z • v) := by
  obtain ⟨c, c0, h⟩ := h
  exact ⟨‖z‖ * c, by positivity, fun k => by rw [act_vsmul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)⟩
lemma Rg.com {a : ℝ} {v : Vec n} (h : Rg P a v) {T : Matrix n n ℂ} (hT : T * P = P * T) : Rg P a (act T v) := by
  obtain ⟨c, c0, h⟩ := h
  have e : ∀ k : ℕ, (1 - P)^k * T = T * (1-P)^k := fun k => by
    have : Commute (1 - P) T := by show (1-P)*T = T*(1-P); rw [sub_mul, mul_sub, hT, one_mul, mul_one]
    exact (this.pow_left k)
  exact ⟨opN T * c, mul_nonneg (opN_nonneg _) c0, fun k => by rw [← act_mul, e, act_mul, mul_assoc]; exact (norm_act_le _ _).trans (mul_le_mul_of_nonneg_left (h k) (opN_nonneg _))⟩
/-- `P T = T (P + κY)` moves the range by at most `3κ` -/
lemma Rg.shift {a κ : ℝ} (hκ : 0 ≤ κ) (ha : a ≤ 1) {v : Vec n} (h : Rg P a v) {T Y : Matrix n n ℂ} (hT : P * T = T * (P + (κ:ℂ) • Y)) (hY : Y * P = P * Y) (oY : opN Y ≤ 3) :
    Rg P (a - 3 * κ) (act T v) := by
  obtain ⟨c, c0, h⟩ := h
  set E : Matrix n n ℂ := -((κ:ℂ) • Y) with hE
  have oE : opN E ≤ 3 * κ := by rw [hE]; refine (opN_neg _).trans ((opN_smul' _ _).trans ?_); rw [Complex.norm_real, Real.norm_of_nonneg hκ]; nlinarith
  have cE : Commute E (1 - P + E) := by
    have : Commute E (1 - P) := by
      show E * (1-P) = (1-P)*E; rw [hE]; simp only [mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hY, one_mul, mul_one, smul_sub, neg_sub_neg, sub_neg_eq_add]; abel
    exact this.add_right (Commute.refl E)
  have e : ∀ k : ℕ, (1 - P)^k * T = T * (1 - P + E)^k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : (1 - P) * T = T * (1 - P + E) := by rw [sub_mul, hT, hE]; noncomm_ring
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, this, mul_assoc, ← pow_succ']
  have b : ∀ k j : ℕ, ‖act ((1 - P + E)^k) (act ((1-P)^j) v)‖ ≤ c * (1-a)^j * (1 - a + 3 * κ)^k := by
    intro k; induction k with
    | zero => intro j; rw [pow_zero, act_one, pow_zero, mul_one]; exact h j
    | succ k ih =>
      intro j
      have e : act ((1 - P + E)^(k+1)) (act ((1-P)^j) v) = act ((1 - P + E)^k) (act ((1-P)^(j+1)) v) + act E (act ((1 - P + E)^k) (act ((1-P)^j) v)) := by
        rw [← act_mul E, ← act_mul (_^k) ((1-P)^(j+1)), ← act_mul _ ((1-P)^j), ← act_mul _ ((1-P)^j), ← act_add]; congr 1
        rw [(cE.pow_right k).eq, pow_succ, pow_succ' (1-P) j]; noncomm_ring
      rw [e]; refine (norm_add_le _ _).trans ((add_le_add (ih (j+1)) ((norm_act_le _ _).trans (mul_le_mul oE (ih j) (norm_nonneg _) (by positivity)))).trans (le_of_eq ?_))
      rw [pow_succ, pow_succ]; ring
  refine ⟨opN T * c, mul_nonneg (opN_nonneg _) c0, fun k => ?_⟩
  rw [← act_mul, e, act_mul, mul_assoc]
  refine (norm_act_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (opN_nonneg _))
  have := b k 0; rw [pow_zero, act_one, pow_zero, mul_one] at this
  rwa [show 1 - (a - 3*κ) = 1 - a + 3*κ by ring]
lemma pow_fcal (hP : Herm P) (k : ℕ) : (1 - P)^k = HI.fcal P fun x => (((1 - x)^k : ℝ) : ℂ) := by
  induction k with
  | zero => simp only [pow_zero, Complex.ofReal_one]; rw [fcal_one hP]
  | succ k ih =>
    have : 1 - P = HI.fcal P fun x => (((1 - x) : ℝ) : ℂ) := by
      have e := fcal_add hP (fun _ => 1) (fun x => (-1:ℂ) * (x:ℂ))
      rw [fcal_smul hP, fcal_id hP, fcal_one hP, neg_one_smul, ← sub_eq_add_neg] at e; rw [← e]; congr 1; funext x; push_cast; ring
    rw [pow_succ, ih, this, fcal_mul hP]; congr 1; funext x; push_cast; ring
/-- functions vanishing on `[a, ∞)` kill the range `P ≥ a` -/
lemma Rg.zero (hP : Herm P) {a : ℝ} (ha : a ≤ 1) {v : Vec n} (h : Rg P a v) {g : ℝ → ℂ} (hg : ∀ x, g x ≠ 0 → x < a) : act (HI.fcal P g) v = 0 := by
  obtain ⟨c, c0, h⟩ := h
  set U := eU P hP with hU
  have key : ∀ i, eE P hP i < a → act Uᴴ v i = 0 := fun i hi => by
    have b : ∀ k : ℕ, ‖act Uᴴ v i‖ * (1 - eE P hP i)^k ≤ (opN Uᴴ * c) * (1-a)^k := fun k => by
      have e : act Uᴴ (act ((1-P)^k) v) i = (((1 - eE P hP i)^k : ℝ):ℂ) * act Uᴴ v i := by
        rw [← act_mul, pow_fcal hP, fcal_def hP, ← mul_assoc, ← mul_assoc, ← hU, hU, eU_mul', one_mul, act_mul, act_apply, Finset.sum_eq_single i]
        · rw [diagonal_apply_eq]
        · intro j _ hj; rw [diagonal_apply_ne _ (Ne.symm hj), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have p : 0 ≤ (1 - eE P hP i)^k := pow_nonneg (by linarith) k
      have := PiLp.norm_apply_le (act Uᴴ (act ((1-P)^k) v)) i
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg p, mul_comm] at this
      refine this.trans ((norm_act_le _ _).trans ?_)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h k) (opN_nonneg _)
    exact norm_eq_zero.mp (le_antisymm (pw0 (by linarith) (by linarith) b) (norm_nonneg _))
  rw [fcal_def hP, act_mul, act_mul, ← hU]
  have : act (diagonal fun i => g (eE P hP i)) (act Uᴴ v) = 0 := by
    ext i; rw [act_apply, Finset.sum_eq_single i]
    · rw [diagonal_apply_eq]
      by_cases hz : g (eE P hP i) = 0
      · rw [hz, zero_mul]; rfl
      · rw [key i (hg _ hz), mul_zero]; rfl
    · intro j _ hj; rw [diagonal_apply_ne _ (Ne.symm hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this, act_zero]
lemma Rg.start (hP : Herm P) (hs : ∀ i, eE P hP i ≤ 1) {a : ℝ} (ha : a ≤ 1) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (hz : ∀ x, f x ≠ 0 → a ≤ x) (v : Vec n) : Rg P a (act (HI.fcal P fun t => (f t : ℂ)) v) := by
  refine ⟨‖v‖, norm_nonneg _, fun k => ?_⟩
  rw [← act_mul, pow_fcal hP, fcal_mul hP, mul_comm ‖v‖]
  refine (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (opN_fcal hP _ (pow_nonneg (by linarith) _) fun i => ?_) (norm_nonneg _))
  have p : 0 ≤ (1 - eE P hP i)^k := pow_nonneg (by linarith [hs i]) k
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p, Real.norm_eq_abs]
  by_cases h : f (eE P hP i) = 0
  · rw [h, abs_zero, mul_zero]; exact pow_nonneg (by linarith) _
  · exact (mul_le_of_le_one_right p (hf _)).trans (pow_le_pow_left₀ (by linarith [hs i]) (by linarith [hz _ h]) k)
end G

/-! ## the two functions -/
def x0 (m0 : ℝ) : ℝ := m0 / 8
def ff (m0 : ℝ) (x : ℝ) : ℝ := stp ((x - m0/4) / (m0/4)) * stp (3 - x)
def ll (m0 : ℝ) (x : ℝ) : ℝ := stp ((x - m0/16) / (m0/16)) * stp (3 - x) * Real.exp (-(Real.log x / 2))
section F
variable {m0 : ℝ} (hm : 0 < m0) (hm1 : m0 ≤ 1)
include hm
lemma ff_z {x : ℝ} (h : ff m0 x ≠ 0) : m0/4 ≤ x := by
  by_contra hc; push_neg at hc; exact h (by unfold ff; rw [stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul])
omit hm in
lemma ff_abs (x : ℝ) : |ff m0 x| ≤ 1 := by
  unfold ff; rw [abs_of_nonneg (mul_nonneg (stp_nn _) (stp_nn _))]; exact mul_le_one₀ (stp_le _) (stp_nn _) (stp_le _)
lemma ff_one {x : ℝ} (h : m0/2 ≤ x) (h1 : x ≤ 1) : ff m0 x = 1 := by
  unfold ff; rw [stp_one (by rw [le_div_iff₀ (by positivity)]; linarith), stp_one (by linarith), one_mul]
lemma ff_s : SmoothCpt (ff m0) := by
  refine ⟨(stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).mul (stp_smooth.comp (contDiff_const.sub contDiff_id)), HasCompactSupport.intro (K := Set.Icc 0 3) isCompact_Icc fun x hx => ?_⟩
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · by_contra h; have := ff_z hm h; linarith
  · unfold ff; rw [stp_zero (show 3-x ≤ 0 by linarith), mul_zero]
lemma ll_one {x : ℝ} (h : x0 m0 ≤ x) (h1 : x ≤ 1) : ll m0 x * x * ll m0 x = 1 := by
  unfold x0 at h
  have x0 : 0 < x := by linarith
  unfold ll; rw [stp_one (by rw [le_div_iff₀ (by positivity)]; linarith), stp_one (by linarith)]
  have s := Real.exp_log x0
  have t : Real.exp (-(Real.log x / 2)) * Real.exp (-(Real.log x / 2)) * Real.exp (Real.log x) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [s] at t; nlinarith
lemma ll_s : SmoothCpt (ll m0) := by
  constructor
  · rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ≤ m0/32
    · have : ll m0 =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show x < m0/16 by linarith)] with y hy
        unfold ll; rw [stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; ring
      exact (contDiffAt_const).congr_of_eventuallyEq this
    · push_neg at hx
      have xp : 0 < x := by linarith
      refine ContDiffAt.mul ?_ ?_
      · exact ((stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).mul (stp_smooth.comp (contDiff_const.sub contDiff_id))).contDiffAt
      · exact Real.contDiff_exp.contDiffAt.comp x (((Real.contDiffAt_log.mpr xp.ne').div_const 2).neg)
  · refine HasCompactSupport.intro (K := Set.Icc 0 3) isCompact_Icc fun x hx => ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx; unfold ll
    rcases hx with hx | hx
    · rw [stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; ring
    · rw [stp_zero (show 3-x ≤ 0 by linarith)]; ring
end F

/-- the algebra of `B` -/
structure Pol {n : Type} [Fintype n] [DecidableEq n] (B Z : Matrix n n ℂ) (κ : ℝ) : Prop where
  k0 : 0 < κ
  k1 : κ ≤ 1
  oB : opN B ≤ 1
  oZ : opN Z ≤ 1
  bb : B * Bᴴ = Bᴴ * B + (κ:ℂ) • Z
  zb : Z * B = B * (Z + ((2 * κ : ℝ):ℂ) • 1)
  zh : Zᴴ = Z
section L
variable {n : Type} [Fintype n] [DecidableEq n] {B Z : Matrix n n ℂ} {κ : ℝ} (p : Pol B Z κ)
/-- the polar operator -/
def Vp (m0 : ℝ) (B : Matrix n n ℂ) : Matrix n n ℂ := B * HI.fcal (Bᴴ * B) fun t => (ll m0 t : ℂ)
include p
lemma Pol.zp : Z * (Bᴴ * B) = Bᴴ * B * Z := by
  have a := p.zb
  have b := congrArg conjTranspose a
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_add, p.zh, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal] at b
  have b' : Z * Bᴴ = Bᴴ * Z - ((2 * κ : ℝ):ℂ) • Bᴴ := by rw [b, add_mul, smul_mul_assoc, one_mul]; abel
  rw [← mul_assoc, b', sub_mul, mul_assoc, a, mul_add, mul_smul_comm, mul_one, mul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc]; abel
lemma Pol.shB {a : ℝ} (ha : a ≤ 1) {v : Vec n} (h : Rg (Bᴴ * B) a v) : Rg (Bᴴ * B) (a - 3 * κ) (act B v) := by
  refine h.shift p.k0.le ha (Y := -(Z + ((2 * κ : ℝ):ℂ) • 1)) ?_ ?_ ?_
  · have e : Bᴴ * B = B * Bᴴ - (κ:ℂ) • Z := by rw [p.bb]; abel
    calc Bᴴ * B * B = (B * Bᴴ - (κ:ℂ) • Z) * B := by rw [← e]
      _ = _ := by rw [sub_mul, smul_mul_assoc, p.zb, smul_neg, mul_add B (Bᴴ * B), mul_neg, mul_smul_comm, mul_assoc]; abel
  · rw [neg_mul, mul_neg, add_mul, mul_add, p.zp, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · refine (opN_neg _).trans ((opN_add _ _).trans ?_)
    have : opN (((2 * κ : ℝ):ℂ) • (1 : Matrix n n ℂ)) ≤ 2 := (opN_smul' _ _).trans (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [p.k0])]; have := opN_one (n := n); have := opN_nonneg (1 : Matrix n n ℂ); nlinarith [p.k0, p.k1])
    linarith [p.oZ]
lemma Pol.shBs {a : ℝ} (ha : a ≤ 1) {v : Vec n} (h : Rg (Bᴴ * B) a v) : Rg (Bᴴ * B) (a - 3 * κ) (act Bᴴ v) :=
  h.shift p.k0.le ha (Y := Z) (by rw [← p.bb, mul_assoc]) p.zp (by linarith [p.oZ])
omit p in
lemma ll_star (m0 : ℝ) : (HI.fcal (Bᴴ * B) fun t => (ll m0 t : ℂ))ᴴ = HI.fcal (Bᴴ * B) fun t => (ll m0 t : ℂ) := by
  rw [fcal_star (P_he B)]; congr 1; funext x; exact Complex.conj_ofReal _
omit p in
lemma llP (m0 : ℝ) (f : ℝ → ℂ) : HI.fcal (Bᴴ * B) f * (Bᴴ * B) = Bᴴ * B * HI.fcal (Bᴴ * B) f := fcal_comm (P_he B) f rfl
variable {m0 : ℝ} (hm : 0 < m0)
include hm
/-- `V†V = 1` on the range -/
lemma Pol.one1 {a : ℝ} (ha : a ≤ 1) (h0 : x0 m0 ≤ a) {v : Vec n} (h : Rg (Bᴴ * B) a v) : act ((Vp m0 B)ᴴ * Vp m0 B) v = v := by
  have e : (Vp m0 B)ᴴ * Vp m0 B = HI.fcal (Bᴴ * B) fun x => ((ll m0 x * x * ll m0 x : ℝ):ℂ) := by
    unfold Vp; rw [conjTranspose_mul, ll_star, mul_assoc, ← mul_assoc Bᴴ]
    nth_rewrite 2 [← fcal_id (P_he B)]; rw [← mul_assoc, fcal_mul (P_he B), fcal_mul (P_he B)]; congr 1; funext x; push_cast; ring
  have z := h.zero (P_he B) ha (g := fun x => if x < a then ((1 - ll m0 x * x * ll m0 x : ℝ):ℂ) else 0) fun x hx => by by_contra hc; exact hx (if_neg hc)
  have e2 : (HI.fcal (Bᴴ * B) fun x => if x < a then ((1 - ll m0 x * x * ll m0 x : ℝ):ℂ) else 0) = 1 - (Vp m0 B)ᴴ * Vp m0 B := by
    have q := fcal_add (P_he B) (fun _ => 1) (fun x => (-1:ℂ) * ((ll m0 x * x * ll m0 x : ℝ):ℂ))
    rw [fcal_smul (P_he B), ← e, fcal_one (P_he B), neg_one_smul, ← sub_eq_add_neg] at q
    rw [← q]; refine fcal_ext (P_he B) fun i => ?_
    split_ifs with hc
    · push_cast; ring
    · rw [ll_one hm (h0.trans (not_lt.mp hc)) (P_spec p.oB i).2]; simp
  rw [e2, act_sub, act_one, sub_eq_zero] at z; exact z.symm
/-- `VV† = 1` on the range -/
lemma Pol.one2 {a : ℝ} (ha : a ≤ 1) (h0 : x0 m0 + 7 * κ ≤ a) {v : Vec n} (h : Rg (Bᴴ * B) a v) : act (Vp m0 B * (Vp m0 B)ᴴ) v = v := by
  have k0 := p.k0
  set l := HI.fcal (Bᴴ * B) fun t => (ll m0 t : ℂ) with hl
  have ls : lᴴ = l := ll_star m0
  have x0p : 0 < x0 m0 := by unfold x0; positivity
  have e : Vp m0 B * (Vp m0 B)ᴴ = B * (l * l) * Bᴴ := by unfold Vp; rw [conjTranspose_mul, ← hl, ls]; simp only [mul_assoc]
  have r1 := p.shBs ha h
  have q1 := p.one1 hm (by linarith) (by linarith) r1
  have e1 : (Vp m0 B)ᴴ * Vp m0 B = Bᴴ * B * (l * l) := by
    unfold Vp; rw [conjTranspose_mul, ← hl, ls, mul_assoc, ← mul_assoc Bᴴ, ← mul_assoc, llP m0, mul_assoc]
  set u := act (Vp m0 B * (Vp m0 B)ᴴ) v - v with hu
  have bu : act Bᴴ u = 0 := by
    have : act Bᴴ u = act (Bᴴ * (Vp m0 B * (Vp m0 B)ᴴ)) v - act Bᴴ v := by rw [hu, act_mul Bᴴ]; exact map_sub (toEuclideanLin Bᴴ) _ _
    rw [this, e, show Bᴴ * (B * (l * l) * Bᴴ) = Bᴴ * B * (l * l) * Bᴴ by simp only [mul_assoc], ← e1, act_mul, q1, sub_self]
  have ru : Rg (Bᴴ * B) (a - 6 * κ) u := by
    refine Rg.sub ?_ (h.mono (by linarith) ha)
    rw [e, act_mul, act_mul]
    have c : l * l * (Bᴴ * B) = Bᴴ * B * (l * l) := by rw [mul_assoc, llP m0, ← mul_assoc, llP m0, mul_assoc]
    have := p.shB (by linarith) (r1.com c); rwa [show a - 3*κ - 3*κ = a - 6*κ by ring] at this
  obtain ⟨c, c0, hc⟩ := ru
  have low : ∀ k : ℕ, ‖u‖ * (1 - κ)^k ≤ c * (1 - (a - 6*κ))^k := fun k => by
    refine le_trans ?_ (hc k)
    have st : ∀ w : Vec n, act Bᴴ w = 0 → act Bᴴ (act (1 - Bᴴ * B) w) = 0 ∧ ‖w‖ * (1 - κ) ≤ ‖act (1 - Bᴴ * B) w‖ := fun w hw => by
      have pw : act (Bᴴ * B) w = -((κ:ℂ) • act Z w) := by
        have : Bᴴ * B = B * Bᴴ - (κ:ℂ) • Z := by rw [p.bb]; abel
        rw [this, act_sub, act_mul, hw, act_zero, zero_sub, act_smul]
      constructor
      · have : act Bᴴ (act (Bᴴ * B) w) = 0 := by
          have zz : Z * Bᴴ = Bᴴ * Z - ((2 * κ : ℝ):ℂ) • Bᴴ := by
            have b := congrArg conjTranspose p.zb
            rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_add, p.zh, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal] at b
            rw [b, add_mul, smul_mul_assoc, one_mul]; abel
          have z2 : Bᴴ * Z = Z * Bᴴ + ((2 * κ : ℝ):ℂ) • Bᴴ := by rw [zz]; abel
          rw [pw]; have : act Bᴴ (-((κ:ℂ) • act Z w)) = -((κ:ℂ) • act (Bᴴ * Z) w) := by rw [act_mul]; simp [act]
          rw [this, z2, act_add, act_mul, hw, act_zero, act_smul, hw]; simp
        rw [act_sub, act_one]; have h2 : act Bᴴ (w - act (Bᴴ * B) w) = act Bᴴ w - act Bᴴ (act (Bᴴ * B) w) := by simp [act]
        rw [h2, hw, this, sub_zero]
      · rw [act_sub, act_one, pw, sub_neg_eq_add]
        have a1 : ‖(κ:ℂ) • act Z w‖ ≤ κ * ‖w‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg k0.le]
          exact mul_le_mul_of_nonneg_left ((norm_act_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) p.oZ)) k0.le
        have := norm_sub_le (w + (κ:ℂ) • act Z w) ((κ:ℂ) • act Z w); rw [add_sub_cancel_right] at this; linarith
    have ind : ∀ k : ℕ, act Bᴴ (act ((1 - Bᴴ * B)^k) u) = 0 ∧ ‖u‖ * (1-κ)^k ≤ ‖act ((1 - Bᴴ * B)^k) u‖ := fun k => by
      induction k with
      | zero => simp only [pow_zero, act_one, mul_one]; exact ⟨bu, le_rfl⟩
      | succ k ih =>
        obtain ⟨a1, a2⟩ := st _ ih.1
        rw [pow_succ', act_mul]; refine ⟨a1, le_trans ?_ a2⟩
        rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih.2 (by linarith [p.k1])
    exact (ind k).2
  have := pw0 (by linarith) (by linarith) low
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
lemma Pol.shV {a : ℝ} (ha : a ≤ 1) {v : Vec n} (h : Rg (Bᴴ * B) a v) : Rg (Bᴴ * B) (a - 3 * κ) (act (Vp m0 B) v) ∧ Rg (Bᴴ * B) (a - 3 * κ) (act (Vp m0 B)ᴴ v) := by
  unfold Vp; rw [conjTranspose_mul, ll_star, act_mul, act_mul]
  exact ⟨p.shB ha (h.com (llP m0 _)), (p.shBs ha h).com (llP m0 _)⟩
end L

lemma evsq {n : Type} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ} (h : Sᴴ = S) (v : Vec n) : (ev v (S * S)).re = ‖act S v‖^2 := by
  unfold ev; rw [act_mul]; nth_rewrite 1 [← h]; rw [← inner_act_left, inner_self_eq_norm_sq_to_K]; norm_cast
/-- functions of `P` in the class -/
def Fp (m0 : ℝ) {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) : Matrix n n ℂ := HI.fcal (Bᴴ * B) fun t => (ff m0 t : ℂ)
set_option maxHeartbeats 3000000 in
/-- **the ladder**.  `Φ r v`: `v` has the quantum numbers of `ψ` shifted by `r` (any property kept by functions of `P`, moved by `B`, `B†`). -/
theorem polLad {n : Type} [Fintype n] [DecidableEq n] {B Z : Matrix n n ℂ} {κ : ℝ} (p : Pol B Z κ) {m0 : ℝ} (hm : 0 < m0) {K : Matrix n n ℂ} {ψ : Vec n} {E g k : ℝ}
    (h1 : ‖ψ‖ = 1) (hE : act K ψ = (E:ℂ) • ψ) (hK : Kᴴ = K) (hP : m0 ≤ (ev ψ (Bᴴ * B)).re) (Φ : ℤ → Vec n → Prop) (Φ0 : Φ 0 ψ)
    (Φf : ∀ r v f, Φ r v → Φ r (act (HI.fcal (Bᴴ * B) f) v)) (Φb : ∀ r v, Φ r v → Φ (r-1) (act B v)) (Φs : ∀ r v, Φ r v → Φ (r+1) (act Bᴴ v)) (Φz : ∀ r v (z : ℂ), Φ r v → Φ r (z • v))
    {ι : Type} (q : ι → Matrix n n ℂ) (qb : ∀ i, q i * B = B * q i) (qbs : ∀ i, q i * Bᴴ = Bᴴ * q i)
    (hlow : ∀ r v, ‖v‖ = 1 → Φ r v → g ≤ (ev v K).re)
    (hd : ∀ r v, ‖v‖ = 1 → Φ r v → (∀ i, ‖act (q i) v‖^2 ≤ 2 / m0 * ‖act (q i) ψ‖^2) →
      ‖ev v (brk (Fp m0 B) (brk K (Fp m0 B)))‖ ≤ k ∧ ‖ev v (brk (Vp m0 B)ᴴ (brk K (Vp m0 B)))‖ ≤ k) :
    ∃ ζ : ℤ → Vec n, ∀ r : ℤ, |(r:ℝ)| ≤ m0 / 300 / κ → ‖ζ r‖ = 1 ∧ Φ r (ζ r) ∧ (ev (ζ r) K).re - g ≤ 2 * (E - g) + (2 / m0 + 6) * k * (1 + (r:ℝ)^2) := by
  have k0 := p.k0
  have hPh := P_he B
  have sp := P_spec (B := B) p.oB
  have op1 : opN (Bᴴ * B) ≤ 1 := (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans p.oB) (opN_nonneg _) p.oB)
  have m1 : m0 ≤ 1 := by
    refine hP.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
    rw [h1, one_mul]; refine (norm_act_le _ _).trans ?_; rw [h1, mul_one]; exact op1
  set F := Fp m0 B with hF
  have Fs : Fᴴ = F := by rw [hF]; unfold Fp; rw [fcal_star hPh]; congr 1; funext x; exact Complex.conj_ofReal _
  set N := ‖act F ψ‖ with hN
  have evF : (ev ψ (F * F)).re = N^2 := evsq Fs ψ
  have N2 : m0 / 2 ≤ N^2 := by
    set S := HI.fcal (Bᴴ * B) fun x => ((Real.sqrt (max 0 (m0/2 + ff m0 x * ff m0 x - x)) : ℝ):ℂ) with hS
    have Ss : Sᴴ = S := by rw [hS, fcal_star hPh]; congr 1; funext x; exact Complex.conj_ofReal _
    have e : S * S = ((m0/2 : ℝ):ℂ) • 1 + F * F - Bᴴ * B := by
      have a1 := fcal_add hPh (fun _ => ((m0/2 : ℝ):ℂ) * 1) (fun x => (ff m0 x : ℂ) * (ff m0 x : ℂ))
      rw [fcal_smul hPh, fcal_one hPh, ← fcal_mul hPh] at a1
      have a2 := fcal_add hPh (fun x => ((m0/2 : ℝ):ℂ) * 1 + (ff m0 x : ℂ) * (ff m0 x : ℂ)) (fun x => (-1:ℂ) * (x:ℂ))
      rw [fcal_smul hPh, fcal_id hPh, a1, neg_one_smul, ← sub_eq_add_neg] at a2
      rw [hF]; unfold Fp; rw [← a2, hS, fcal_mul hPh]; refine fcal_ext hPh fun i => ?_
      have nn : 0 ≤ m0/2 + ff m0 (eE _ hPh i) * ff m0 (eE _ hPh i) - eE _ hPh i := by
        by_cases h : m0/2 ≤ eE _ hPh i
        · rw [ff_one hm h (sp i).2]; linarith [(sp i).2]
        · push_neg at h; nlinarith [mul_self_nonneg (ff m0 (eE _ hPh i))]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_max_left _ _), max_eq_right nn]; push_cast; ring
    have b : 0 ≤ (ev ψ (S * S)).re := by rw [evsq Ss]; exact sq_nonneg _
    have e3 : (ev ψ (((m0/2 : ℝ):ℂ) • 1 + F * F - Bᴴ * B)).re = m0/2 + N^2 - (ev ψ (Bᴴ * B)).re := by
      have : ev ψ (((m0/2 : ℝ):ℂ) • 1 + F * F - Bᴴ * B) = ((m0/2 : ℝ):ℂ) + ev ψ (F * F) - ev ψ (Bᴴ * B) := by
        unfold ev; rw [act_sub, act_add, act_smul, act_one, inner_sub_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
      rw [this, Complex.sub_re, Complex.add_re, evF, Complex.ofReal_re]
    rw [e, e3] at b; linarith
  have Np : 0 < N := by by_contra h; have : N = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _); rw [this] at N2; norm_num at N2; linarith
  set ζ0 : Vec n := ((N⁻¹ : ℝ):ℂ) • act F ψ with hζ0
  have nr : ‖((N⁻¹ : ℝ):ℂ)‖ = N⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have z1 : ‖ζ0‖ = 1 := by rw [hζ0, norm_smul, nr, ← hN, inv_mul_cancel₀ Np.ne']
  have zΦ : Φ 0 ζ0 := Φz _ _ _ (Φf _ _ _ Φ0)
  have qc : ∀ i f, q i * HI.fcal (Bᴴ * B) f = HI.fcal (Bᴴ * B) f * q i := fun i f => (fcal_comm hPh f (by rw [mul_assoc, ← qb, ← mul_assoc, ← qbs, mul_assoc])).symm
  have twom : (1:ℝ) ≤ 2 / m0 := by rw [le_div_iff₀ hm]; linarith
  have zq : ∀ i, ‖act (q i) ζ0‖^2 ≤ 2 / m0 * ‖act (q i) ψ‖^2 := fun i => by
    have oF : opN F ≤ 1 := opN_fcal hPh _ zero_le_one fun j => by rw [Complex.norm_real]; exact ff_abs _
    have a : ‖act (q i) (act F ψ)‖ ≤ ‖act (q i) ψ‖ := by
      rw [← act_mul, hF]; unfold Fp; rw [qc, act_mul]; exact (norm_act_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) oF)
    rw [hζ0, act_vsmul, norm_smul, nr, mul_pow]
    have b : (N⁻¹)^2 ≤ 2 / m0 := by rw [inv_pow, inv_le_comm₀ (pow_pos Np 2) (div_pos two_pos hm), inv_div]; exact N2
    exact mul_le_mul b (pow_le_pow_left₀ (norm_nonneg _) a 2) (by positivity) (by positivity)
  have kn : 0 ≤ k := (norm_nonneg _).trans (hd 0 ζ0 z1 zΦ zq).1
  -- start
  have e0 : (ev ζ0 K).re ≤ E + k / m0 := by
    have a := (hd 0 ψ h1 Φ0 fun i => le_mul_of_one_le_left (sq_nonneg _) twom).1
    have x1 : ev ψ (F * K * F) = ev (act F ψ) K := by unfold ev; rw [inner_act_left, Fs, ← act_mul, ← act_mul, mul_assoc]
    have x2 : ev ψ (F * F * K) = (E:ℂ) * ev ψ (F * F) := by unfold ev; rw [act_mul, hE, act_vsmul, inner_smul_right]
    have x3 : ev ψ (K * (F * F)) = (E:ℂ) * ev ψ (F * F) := by
      unfold ev; rw [act_mul]; nth_rewrite 1 [← hK]; rw [← inner_act_left, hE, inner_smul_left, Complex.conj_ofReal]
    have x4 : ev ψ (brk F (brk K F)) = 2 * ev (act F ψ) K - 2 * ((E:ℂ) * ev ψ (F * F)) := by
      have : brk F (brk K F) = F * K * F - F * F * K - K * (F * F) + F * K * F := by unfold brk; noncomm_ring
      rw [this, ← x1]
      have y : ev ψ (F * K * F - F * F * K - K * (F * F) + F * K * F) = ev ψ (F * K * F) - ev ψ (F * F * K) - ev ψ (K * (F * F)) + ev ψ (F * K * F) := by
        unfold ev; rw [act_add, act_sub, act_sub, inner_add_right, inner_sub_right, inner_sub_right]
      rw [y, x2, x3]; ring
    have x5 := (Complex.re_le_norm _).trans a
    rw [x4, Complex.sub_re] at x5
    have y1 : ((2:ℂ) * ev (act F ψ) K).re = 2 * (ev (act F ψ) K).re := by simp
    have y2 : ((2:ℂ) * ((E:ℂ) * ev ψ (F * F))).re = 2 * (E * N^2) := by rw [← evF]; simp
    rw [y1, y2] at x5
    have x6 : (ev ζ0 K).re = N⁻¹^2 * (ev (act F ψ) K).re := by
      have : ev ζ0 K = ((N⁻¹^2 : ℝ):ℂ) * ev (act F ψ) K := by unfold ev; rw [hζ0, act_vsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [x6, inv_pow, inv_mul_le_iff₀ (by positivity)]
    have : k / 2 ≤ N^2 * (k / m0) := by
      calc k/2 = m0/2 * (k/m0) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right N2 (by positivity)
    nlinarith
  have zR : Rg (Bᴴ * B) (m0/4) ζ0 := (Rg.start hPh (fun i => (sp i).2) (by linarith) ff_abs (fun x hx => ff_z hm hx) ψ).smul _
  set V := Vp m0 B with hV
  have qV : ∀ i, q i * V = V * q i := fun i => by rw [hV]; unfold Vp; rw [← mul_assoc, qb, mul_assoc, qc, mul_assoc]
  have qVs : ∀ i, q i * Vᴴ = Vᴴ * q i := fun i => by rw [hV]; unfold Vp; rw [conjTranspose_mul, ll_star, ← mul_assoc, qc, mul_assoc, qbs, mul_assoc]
  have ΦV : ∀ r v, Φ r v → Φ (r-1) (act V v) := fun r v h => by rw [hV]; unfold Vp; rw [act_mul]; exact Φb _ _ (Φf _ _ _ h)
  have ΦVs : ∀ r v, Φ r v → Φ (r+1) (act Vᴴ v) := fun r v h => by rw [hV]; unfold Vp; rw [conjTranspose_mul, ll_star, act_mul]; exact Φf _ _ _ (Φs _ _ h)
  have iso : ∀ (A : Matrix n n ℂ) (v : Vec n), act (Aᴴ * A) v = v → ‖act A v‖ = ‖v‖ := fun A v h => by
    have : (inner ℂ (act A v) (act A v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)
  refine ⟨fun r => if 0 ≤ r then act (Vᴴ^r.toNat) ζ0 else act (V^(-r).toNat) ζ0, fun r hr => ?_⟩
  by_cases r0 : r = 0
  · subst r0; simp only [le_refl, if_true, Int.toNat_zero, pow_zero, act_one]
    refine ⟨z1, zΦ, ?_⟩
    have g0 := hlow 0 ψ h1 Φ0
    have : (ev ψ K).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
    rw [this] at g0
    have : k / m0 ≤ (2 / m0 + 6) * k * (1 + ((0:ℤ):ℝ)^2) := by
      have : 0 ≤ k / m0 := by positivity
      have e : (2 / m0 + 6) * k * (1 + ((0:ℤ):ℝ)^2) = 2 * (k / m0) + 6 * k := by push_cast; ring
      rw [e]; linarith
    linarith
  set m := r.natAbs with hmd
  have mp : 1 ≤ m := Int.natAbs_pos.mpr r0
  have mr : (m:ℝ) = |(r:ℝ)| := by rw [hmd, Nat.cast_natAbs, Int.cast_abs]
  have mk : (m:ℝ) * κ ≤ m0 / 300 := by rw [mr]; rwa [le_div_iff₀ k0] at hr
  have mp' : (1:ℝ) ≤ m := by exact_mod_cast mp
  have kk : κ ≤ m0 / 300 := by nlinarith
  -- down
  have dn : ∀ i, i ≤ m → Rg (Bᴴ * B) (m0/4 - 3 * κ * i) (act (V^i) ζ0) ∧ ‖act (V^i) ζ0‖ = 1 ∧ Φ (-(i:ℤ)) (act (V^i) ζ0) ∧ (∀ j, ‖act (q j) (act (V^i) ζ0)‖ = ‖act (q j) ζ0‖) ∧ act (Vᴴ^i) (act (V^i) ζ0) = ζ0 := by
    intro i; induction i with
    | zero => intro _; simp only [pow_zero, act_one, Nat.cast_zero, mul_zero, sub_zero, neg_zero]; exact ⟨zR, z1, zΦ, by simp, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (by omega)
      have ib : (i:ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
      have ik : (i:ℝ) * κ ≤ m0/300 := (mul_le_mul_of_nonneg_right ib k0.le).trans mk
      have ap : 0 ≤ (i:ℝ) * κ := by positivity
      have li : m0/4 - 3 * κ * i = m0/4 - 3 * ((i:ℝ) * κ) := by ring
      have c1 : m0/4 - 3 * κ * i ≤ 1 := by rw [li]; linarith
      have o1 := p.one1 hm c1 (by unfold x0; rw [li]; linarith) a1
      rw [← hV] at o1
      have e : act (V^(i+1)) ζ0 = act V (act (V^i) ζ0) := by rw [pow_succ', act_mul]
      rw [e]
      refine ⟨?_, by rw [iso V _ o1, a2], ?_, fun j => ?_, ?_⟩
      · have := (p.shV hm c1 a1).1; push_cast; rwa [show m0/4 - 3*κ*(i+1) = m0/4 - 3*κ*i - 3*κ by ring]
      · have := ΦV _ _ a3; push_cast; rwa [show -((i:ℤ)+1) = -(i:ℤ) - 1 by ring]
      · rw [← act_mul, qV, act_mul, iso V _ (by rw [← act_mul, mul_assoc, ← qV, ← mul_assoc, ← qVs, mul_assoc, act_mul, o1]), a4]
      · rw [pow_succ, act_mul, ← act_mul Vᴴ V, o1, a5]
  obtain ⟨b1, b2, b3, b4, b5⟩ := dn m le_rfl
  set w : ℕ → Vec n := fun j => act (Vᴴ^j) (act (V^m) ζ0) with hw
  have up : ∀ j, j ≤ 2 * m → Rg (Bᴴ * B) (m0/4 - 3 * κ * (m + j)) (w j) ∧ ‖w j‖ = 1 ∧ Φ ((j:ℤ) - m) (w j) ∧ (∀ i, ‖act (q i) (w j)‖ = ‖act (q i) ζ0‖) := by
    intro j; induction j with
    | zero => intro _; simp only [hw, pow_zero, act_one, Nat.cast_zero, add_zero, zero_sub]; exact ⟨b1, b2, b3, b4⟩
    | succ j ih =>
      intro hj
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      have ib : (j:ℝ) ≤ 2 * m := by exact_mod_cast (by omega : j ≤ 2 * m)
      have ik : (j:ℝ) * κ ≤ 2 * (m0/300) := (mul_le_mul_of_nonneg_right ib k0.le).trans (by linarith)
      have ap : 0 ≤ (j:ℝ) * κ := by positivity
      have ap' : 0 ≤ (m:ℝ) * κ := by positivity
      have li : m0/4 - 3 * κ * (m + j) = m0/4 - 3 * ((m:ℝ) * κ) - 3 * ((j:ℝ) * κ) := by ring
      have c1 : m0/4 - 3 * κ * (m + j) ≤ 1 := by rw [li]; linarith
      have o2 := p.one2 hm c1 (by unfold x0; rw [li]; linarith) a1
      rw [← hV] at o2
      have o2' : act (Vᴴᴴ * Vᴴ) (w j) = w j := by rw [conjTranspose_conjTranspose]; exact o2
      have e : w (j+1) = act Vᴴ (w j) := by simp only [hw]; rw [pow_succ', act_mul]
      rw [e]
      refine ⟨?_, by rw [iso _ _ o2', a2], ?_, fun i => ?_⟩
      · have := (p.shV hm c1 a1).2; push_cast; rwa [show m0/4 - 3*κ*(m+(j+1)) = m0/4 - 3*κ*(m+j) - 3*κ by ring]
      · have := ΦVs _ _ a3; push_cast; rwa [show (j:ℤ) + 1 - m = (j:ℤ) - m + 1 by ring]
      · rw [← act_mul, qVs, act_mul, iso Vᴴ _ (by rw [← act_mul, conjTranspose_conjTranspose, mul_assoc, ← qVs, ← mul_assoc, ← qV, mul_assoc, act_mul, o2]), a4]
  have ones : ∀ j, j ≤ 2 * m → act (Vᴴ * V) (w j) = w j ∧ act (V * Vᴴ) (w j) = w j := fun j hj => by
    have a1 := (up j hj).1
    have ib : (j:ℝ) ≤ 2 * m := by exact_mod_cast hj
    have ik : (j:ℝ) * κ ≤ 2 * (m0/300) := (mul_le_mul_of_nonneg_right ib k0.le).trans (by linarith)
    have ap : 0 ≤ (j:ℝ) * κ := by positivity
    have ap' : 0 ≤ (m:ℝ) * κ := by positivity
    have li : m0/4 - 3 * κ * (m + j) = m0/4 - 3 * ((m:ℝ) * κ) - 3 * ((j:ℝ) * κ) := by ring
    have c1 : m0/4 - 3 * κ * (m + j) ≤ 1 := by rw [li]; linarith
    exact ⟨p.one1 hm c1 (by unfold x0; rw [li]; linarith) a1, p.one2 hm c1 (by unfold x0; rw [li]; linarith) a1⟩
  set e : ℕ → ℝ := fun j => (ev (w j) K).re with he
  have sd : ∀ j, j + 1 ≤ 2 * m - 1 → |e (j+2) + e j - 2 * e (j+1)| ≤ k := fun j hj => by
    have a := ones (j+1) (by omega)
    have h45 := H45_identity K V (w (j+1)) a.1 a.2
    have u2 : act Vᴴ (w (j+1)) = w (j+2) := by simp only [hw]; rw [← act_mul, ← pow_succ']
    have u0 : act V (w (j+1)) = w j := by
      have : w (j+1) = act Vᴴ (w j) := by simp only [hw]; rw [pow_succ', act_mul]
      rw [this, ← act_mul]; exact (ones j (by omega)).2
    rw [u2, u0] at h45
    obtain ⟨-, c2, c3, c4⟩ := up (j+1) (by omega)
    have := (hd _ _ c2 c3 fun i => by rw [c4]; exact zq i).2
    rw [← h45] at this
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans this)
    congr 1; simp [he]
  have L := ladder kn sd
  have l1 := abs_le.mp (L m (by omega)); have l2 := abs_le.mp (L (2*m) (by omega))
  have wm : w m = ζ0 := b5
  have em : e m ≤ E + k / m0 := by simp only [he]; rw [wm]; exact e0
  have w0 : w 0 = act (V^m) ζ0 := by simp only [hw, pow_zero, act_one]
  have ups := up (2*m) le_rfl
  have w2 : w (2*m) = act (Vᴴ^m) ζ0 := by simp only [hw]; rw [two_mul, pow_add, act_mul, b5]
  have g1 : g ≤ e 0 := hlow _ _ (up 0 (by omega)).2.1 (up 0 (by omega)).2.2.1
  have g2 : g ≤ e (2*m) := hlow _ _ ups.2.1 ups.2.2.1
  have mr2 : (r:ℝ)^2 = (m:ℝ)^2 := by rw [mr, sq_abs]
  have sum : e 0 + e (2*m) ≤ 2 * (E + k/m0) + 6 * k * (m:ℝ)^2 := by
    push_cast at l2
    have q : k * (2 * (m:ℝ))^2 = 4 * (k * (m:ℝ)^2) := by ring
    rw [q] at l2; linarith [l1.1, l1.2, l2.1, l2.2]
  have fin : 2 * (k/m0) + 6 * k * (m:ℝ)^2 ≤ (2/m0+6) * k * (1 + (r:ℝ)^2) := by
    rw [mr2]; have a : 0 ≤ k/m0 := div_nonneg kn hm.le
    have : (2/m0+6) * k * (1 + (m:ℝ)^2) = 2*(k/m0) + 6 * k * (m:ℝ)^2 + 2*(k/m0)*(m:ℝ)^2 + 6*k := by field_simp; ring
    rw [this]; have := mul_nonneg (mul_nonneg zero_le_two a) (sq_nonneg (m:ℝ)); linarith
  rcases lt_or_gt_of_ne r0 with hneg | hpos
  · have t : (-r).toNat = m := by omega
    have rr : r = ((0:ℕ):ℤ) - m := by omega
    simp only [if_neg (not_le.mpr hneg)]; rw [t, ← w0]
    refine ⟨(up 0 (by omega)).2.1, by rw [rr]; exact (up 0 (by omega)).2.2.1, ?_⟩
    show e 0 - g ≤ _; linarith
  · have t : r.toNat = m := by omega
    have rr : r = ((2*m:ℕ):ℤ) - m := by omega
    simp only [if_pos hpos.le]; rw [t, ← w2]
    refine ⟨ups.2.1, by rw [rr]; exact ups.2.2.1, ?_⟩
    show e (2*m) - g ≤ _; linarith
#print axioms polLad
end FH.HX
