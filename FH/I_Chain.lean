/-
FH.I_Chain: Theorem I.16 as an application of I.2, I.3, I.5, I.11 - I.15 and the inputs from Part H (the working text.md, 2110-2126).
Every hypothesis of every citation is discharged here.  The argument "pass to a subsequence" of the text is replaced by:
first the last sentence of I.16 (by contradiction, one sequence), then the finitely many small displacements uniformly.
-/
import FH.I_Stmt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker

noncomputable section
namespace FH.HI

/-! ### small facts -/
lemma rep_eq_zero {L : ℕ} [NeZero L] (k : ZMod L) : rep L k = 0 ↔ k = 0 := by
  have h := ZMod.val_lt k
  unfold rep
  constructor
  · intro h0
    have : k.val = 0 := by split_ifs at h0 <;> omega
    exact (ZMod.val_eq_zero k).mp this
  · rintro rfl; simp

lemma mom_eq_zero {L : ℕ} [NeZero L] (k : ZMod L) : mom L k = 0 ↔ k = 0 := by
  rw [← rep_eq_zero k]
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hp := Real.pi_ne_zero
  simp [mom, hL, hp]

lemma pinf_nonneg {L : ℕ} (p : Site L) : 0 ≤ pinf p := le_max_of_le_left (abs_nonneg _)
lemma pinf_eq_zero {L : ℕ} [NeZero L] (p : Site L) : pinf p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : |pj p false| ≤ 0 := h ▸ le_max_left _ _
    have h2 : |pj p true| ≤ 0 := h ▸ le_max_right _ _
    have h1' := (mom_eq_zero p.1).mp (abs_nonpos_iff.mp h1)
    have h2' := (mom_eq_zero p.2).mp (abs_nonpos_iff.mp h2)
    exact Prod.ext h1' h2'
  · rintro rfl
    have : ∀ j, pj (0 : Site L) j = 0 := by
      intro j; unfold pj; rw [mom_eq_zero]; cases j <;> rfl
    simp [pinf, this]

/-- disk = zero mode + punctured disk -/
lemma disk_split {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ)
    (ρ : Matrix C C ℂ) {u : ℝ} (hu : 0 < u) : mDisk b ρ u = mZero b ρ + mPunct b ρ u := by
  unfold mDisk mPunct massD mZero
  have h0 : (ex ρ ((bp b 0)ᴴ * bp b 0)).re
      = ∑ p : Site L, if p = 0 then (ex ρ ((bp b p)ᴴ * bp b p)).re else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ (0 : Site L)]; simp
  rw [h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = 0
  · subst hp
    have : pinf (0 : Site L) = 0 := (pinf_eq_zero _).mpr rfl
    simp [this, hu.le]
  · have : 0 < pinf p := lt_of_le_of_ne (pinf_nonneg p) (fun h => hp ((pinf_eq_zero p).mp h.symm))
    simp [this, hp]

lemma vst_ev {n : Type*} [Fintype n] [DecidableEq n] (v w : Vec n) :
    ev w (vst v) = ((‖inner ℂ v w‖^2 : ℝ) : ℂ) := by
  have h1 : act (vst v) w = (inner ℂ v w) • v := by
    ext i
    rw [act_apply]
    simp only [vst, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ev, h1, inner_smul_right, ← inner_conj_symm w v, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma act_sum {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℂ) (v : Vec n) :
    act (∑ i ∈ s, A i) v = ∑ i ∈ s, act (A i) v := by
  simp [act, map_sum]

/-- A normalised projection is a state. -/
lemma normProj_state {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} {G : Set (Vec n)}
    (h : IsNormProj ρ G) : IsState ρ := by
  obtain ⟨d, χ, hd, hon, -, -, rfl⟩ := h
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_, ?_⟩
  · unfold Herm
    rw [conjTranspose_smul, conjTranspose_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      ext a b; simp [vst, conjTranspose_apply, mul_comm]
  · intro v
    have : ev v (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) = (((d:ℝ)⁻¹ * ∑ i, ‖inner ℂ (χ i) v‖^2 : ℝ) : ℂ) := by
      rw [ev, act_smul, inner_smul_right, act_sum, inner_sum]
      have : ∀ i, inner ℂ v (act (vst (χ i)) v) = ((‖inner ℂ (χ i) v‖^2 : ℝ) : ℂ) := fun i => vst_ev _ _
      simp only [this]; push_cast; rfl
    rw [this, Complex.ofReal_re]; positivity
  · rw [trace_smul, trace_sum]
    have : ∀ i, (vst (χ i)).trace = 1 := by
      intro i
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (χ i)
      rw [hon.1 i, PiLp.inner_apply] at h1
      simp only [trace, diag_apply, vst]
      simpa [RCLike.inner_apply] using h1
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast hd.ne')

lemma ev_re_ge {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (v : Vec n) (hv : ‖v‖ = 1) : -opN H ≤ (ev v H).re := by
  have h1 : ‖ev v H‖ ≤ ‖v‖ * ‖act H v‖ := norm_inner_le_norm _ _
  have h2 := norm_act_le H v
  rw [hv, one_mul] at h1; rw [hv, mul_one] at h2
  have h3 := (Complex.abs_re_le_norm (ev v H)).trans (h1.trans h2)
  exact (abs_le.mp h3).1

/-- the infimum defining `gs` is a lower bound on unit vectors -/
lemma gs_le {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (v : Vec n) (hv : ‖v‖ = 1) : gs H ≤ (ev v H).re :=
  csInf_le ⟨-opN H, by rintro r ⟨w, hw, rfl⟩; exact ev_re_ge H w hw⟩ ⟨v, hv, rfl⟩

lemma eV_norm {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : Herm H) (i : n) : ‖eV H hH i‖ = 1 := by
  have := eV_inner H hH i i
  rw [inner_self_eq_norm_sq_to_K, if_pos rfl] at this
  have h2 : ‖eV H hH i‖^2 = 1 := by apply Complex.ofReal_injective; push_cast; exact this
  nlinarith [norm_nonneg (eV H hH i)]

/-- variational inequality for density matrices -/
lemma ex_ge_gs {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (h : IsState ρ) (H : Matrix n n ℂ) :
    gs H ≤ (ex ρ H).re := by
  obtain ⟨hh, hpos, htr⟩ := h
  have hp : ∀ i, 0 ≤ eE ρ hh i := by
    intro i; have := hpos (eV ρ hh i)
    rw [ev, eV_eig, inner_smul_right, eV_inner] at this; simpa using this
  have h1 : ∑ i, eE ρ hh i = 1 := by
    have h2 := trace_fcal hh (fun x => (x:ℂ))
    rw [fcal_id hh, htr] at h2
    apply Complex.ofReal_injective; push_cast; exact h2.symm
  have h3 : ex ρ H = ∑ i, (eE ρ hh i : ℂ) * ev (eV ρ hh i) H := by
    unfold ex
    conv_lhs => rw [eU_spec ρ hh]
    rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, diagonal_mul]
    congr 1
    rw [ev, PiLp.inner_apply]
    simp only [mul_apply, act_apply, eV_apply, RCLike.inner_apply, conjTranspose_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [← starRingEnd_apply]; ring
  rw [h3, Complex.re_sum]
  calc gs H = ∑ i, eE ρ hh i * gs H := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (gs_le H _ (eV_norm ρ hh i)) (hp i)

lemma exc_nonneg {L : ℕ} [NeZero L] {σ : SOp L} (h : IsState σ) : 0 ≤ exc σ := by
  unfold exc EX
  have := ex_ge_gs h (HX L)
  apply div_nonneg (by linarith); unfold Nn; positivity

lemma Nn_tendsto : Tendsto (fun L : ℕ => Nn L) atTop atTop := by
  unfold Nn
  exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- the last term of (R2) tends to zero -/
lemma tail_tendsto (C : ℝ) : Tendsto (fun L : ℕ => C * (Nn L)^(-(1/4):ℝ) * Real.log (2 * Nn L)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x^((1:ℝ)/4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun L : ℕ => 2 * Nn L) atTop atTop := Nn_tendsto.const_mul_atTop (by norm_num)
  have h3 := (h1.comp h2).const_mul (C * (2:ℝ)^((1:ℝ)/4))
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hN : 0 < Nn L := by unfold Nn; positivity
  simp only [Function.comp]
  rw [Real.mul_rpow (by norm_num) hN.le, Real.rpow_neg hN.le]
  have : (2:ℝ)^((1:ℝ)/4) ≠ 0 := by positivity
  have : (Nn L)^((1:ℝ)/4) ≠ 0 := by positivity
  field_simp

lemma ev_of {P : ℕ → Prop} (h : ∀ᶠ L in atTop, P L) : ∃ Λ : ℕ, ∀ L ≥ Λ, P L := eventually_atTop.mp h

/-- everything Part I supplies at one `(ε, L)`, `L ≥ Λ(ε, θ)` -/
structure Bundle (D : Local) (C ε θ : ℝ) (L : ℕ) [NeZero L] (ρL : FOp L) (σ0 σ : SOp L) (z : ℝ) : Prop where
  read : ∀ y, y ≠ 0 → |corr ρL y - D.dstar^2 * (ex σ0 ((bS L 0)ᴴ * bS L y)).re| ≤ C * ε
  same : D.dstar^2 / 2 - C * ε ≤ corr ρL 0
  sum : D.dstar^2 * z - C * ε - θ ≤ ord1 ρL
  sqr : ∀ a b c y, corr ρL (sq L a b c y) = corr ρL y
  st : IsState σ0
  tr : TransInv σ0
  ex0 : exc σ0 ≤ C * ε
  punct : ∀ u, 0 < u → u ≤ 1/2 → mPunct (bS L) σ0 u ≤ C * (u^((2:ℝ)/3) + u^2) + θ
  zero : mZero (bS L) σ0 = z
  mass : ∀ u, 0 < u → u ≤ 1e-13 → C * ε ≤ u^3 → 0.0305 - C * ε^2 * ε - (C * (u^((2:ℝ)/3) + u^2) + θ) ≤ z
  sy : Symm σ
  exs : exc σ ≤ C * ε
  avg : ∀ y, y ≠ 0 → (ex σ ((bS L 0)ᴴ * bS L y)).re =
        (1/8) * ∑ i : Bool × Bool × Bool, (ex σ0 ((bS L 0)ᴴ * bS L (sq L i.1 i.2.1 i.2.2 y))).re

theorem bundle (D : Local) {CT Ctr c Cβ εH C3 ε3 C5 ε5 C13 ε13 C14 ε14 : ℝ}
    (hε : 0 < εH ∧ 0 < ε3 ∧ 0 < ε5 ∧ 0 < ε13 ∧ 0 < ε14)
    (hC : 0 ≤ C3 ∧ 0 ≤ C5 ∧ 0 ≤ C13 ∧ 0 ≤ C14)
    (hH : HInput D CT Ctr c Cβ εH) (h2 : I_2 D) (h3 : I_3 D Ctr C3 ε3) (h5 : I_5 D CT Ctr c Cβ C5 ε5) (h11 : I_11)
    (h13 : I_13 D Ctr C13 ε13) (h14 : I_14 D Ctr C14 ε14)
    (hcov : ∀ (L : ℕ) (_ : NeZero L) (ε μ : ℝ) (ρ : FOp L), Even L → 4 ≤ L → IsRhoT D L ε μ ρ → TransInvF ρ) :
    ∃ C ε0 : ℝ, 0 < C ∧ 0 < ε0 ∧ ∀ ε, 0 < ε → ε < ε0 → ∀ θ > 0, ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L →
      ∀ ρL, IsRhoL D L ε ρL → ∃ σ0 σ z, Bundle D C ε θ L ρL σ0 σ z := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hε
  obtain ⟨c1, c2, c3, c4⟩ := hC
  set C := C3 + C5 + C13 + C14 + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, min εH (min ε3 (min ε5 (min ε13 ε14))), hCpos, by simp [*], ?_⟩
  intro ε h0 hlt θ hθ
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3, l4, l5⟩ := hlt
  obtain ⟨ΛH, HH⟩ := hH ε h0 l1
  obtain ⟨Λ3, H3⟩ := h3 ε h0 l2
  obtain ⟨Λ5, H5⟩ := h5 ε h0 l3
  obtain ⟨Λ13, H13⟩ := h13 ε h0 l4
  obtain ⟨Λ14, H14⟩ := h14 ε h0 l5
  obtain ⟨Λt, Ht⟩ := ev_of ((tail_tendsto C5).eventually (gt_mem_nhds hθ))
  obtain ⟨Λn, Hn⟩ := ev_of (((tendsto_const_nhds (x := (64:ℝ))).div_atTop Nn_tendsto).eventually (gt_mem_nhds hθ))
  refine ⟨ΛH + Λ3 + Λ5 + Λ13 + Λ14 + Λt + Λn + 10^11, ?_⟩
  intro L nz hev hL ρL hρL
  obtain ⟨μ, hin⟩ := HH L nz hev (by omega)
  obtain ⟨hμ, hT1, htr⟩ := hin
  have hNpos : 0 < Nn L := by
    unfold Nn; have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L); positivity
  obtain ⟨hρT, r1, r2, r3, r4⟩ := H14 L nz hev (by omega) μ hμ htr ρL hρL
  set ρ := Urot D L ε * ρL * (Urot D L ε)ᴴ
  have hst : IsState ρ := normProj_state hρT
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := h2 L nz hev ρ hst
  obtain ⟨q1, q2⟩ := H3 L nz hev (by omega) μ hμ htr ρ (Or.inr hρT)
  obtain ⟨g1, g2, g3, g4⟩ := H13 L nz hev (by omega) μ hμ htr ρ hρT
  have hp := H5 L nz hev (by omega) μ ⟨hμ, hT1, htr⟩ ρ (Or.inr hρT)
  have mono : ∀ {K x : ℝ}, K ≤ C → 0 ≤ x → K * x ≤ C * x := fun h hx => mul_le_mul_of_nonneg_right h hx
  have k3 : C3 ≤ C := by linarith
  have k5 : C5 ≤ C := by linarith
  have k13 : C13 ≤ C := by linarith
  have k14 : C14 ≤ C := by linarith
  have mP : ∀ u, mPunct (bS L) (fill D ρ) u = mPunct D.bF ρ u := by
    intro u; unfold mPunct massD
    exact Finset.sum_congr rfl fun p _ => by rw [f5 p]
  have mZ : mZero (bS L) (fill D ρ) = mZero D.bF ρ := by unfold mZero; rw [f5 0]
  have R : ∀ u, 0 < u → u ≤ 1/2 → mPunct D.bF ρ u ≤ C * (u^((2:ℝ)/3) + u^2) + θ := by
    intro u hu hu2
    have h1 := hp u hu hu2
    unfold R2rhs at h1
    have h2' := Ht L (by omega)
    have h3' : C5 * (u^((2:ℝ)/3) + u^2) ≤ C * (u^((2:ℝ)/3) + u^2) := mono k5 (by positivity)
    linarith
  refine ⟨fill D ρ, avgS (fill D ρ), mZero D.bF ρ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, f1, f2 (hcov L nz ε μ ρ hev (by omega) hρT), ?_, ?_, mZ, ?_, g1, ?_, ?_⟩
  · intro y hy
    have h1 := r1 y hy
    rw [← f3 0 y] at h1
    have h2' := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.re_ofReal_mul] at h2'
    exact h2'.trans (mono k14 h0.le)
  · have := mono k14 h0.le; linarith
  · have h1 := mono k14 h0.le
    have h2' := Hn L (by omega)
    linarith
  · intro a b c y; unfold corr; rw [r4]
  · unfold exc
    rw [div_le_iff₀ hNpos]
    have := mul_le_mul_of_nonneg_right (mono k3 h0.le) hNpos.le
    linarith
  · intro u hu hu2; rw [mP]; exact R u hu hu2
  · intro u hu hu13 hcu
    have hs : exc (avgS (fill D ρ)) ≤ u^3 := g2.trans ((mono k13 h0.le).trans hcu)
    have h1 := h11 L nz hev (by omega) u hu hu13 _ g1 hs
    have h2' := (g3 u hu).1
    rw [disk_split D.bF ρ hu] at h2'
    have h3' := R u hu (by linarith [hu13, (by norm_num : (1e-13:ℝ) ≤ 1/2)])
    have h4 := (abs_le.mp h2').2
    have h5' : C13 * ε^2 * ε ≤ C * ε^2 * ε := by
      rw [mul_assoc, mul_assoc]; exact mono k13 (by positivity)
    linarith
  · exact g2.trans (mono k13 h0.le)
  · intro y hy; rw [g4 y hy]
    simp only [f3]

lemma cube_root {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) : ((C*ε)^((1:ℝ)/3))^3 = C * ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- the errors in (I31) at `u_0 = (Cε)^{1/3}` tend to zero with `ε` -/
lemma err_tendsto {C : ℝ} (hC : 0 < C) : Tendsto (fun ε : ℝ => C * ε^2 * ε +
    C * (((C*ε)^((1:ℝ)/3))^((2:ℝ)/3) + ((C*ε)^((1:ℝ)/3))^2)) (𝓝 0) (𝓝 0) := by
  have : Continuous (fun ε : ℝ => C * ε^2 * ε + C * (((C*ε)^((1:ℝ)/3))^((2:ℝ)/3) + ((C*ε)^((1:ℝ)/3))^2)) := by
    have h1 : Continuous (fun ε : ℝ => (C*ε)^((1:ℝ)/3)) :=
      (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
    exact ((continuous_const.mul (continuous_id.pow 2)).mul continuous_id).add
      (continuous_const.mul ((h1.rpow_const (fun _ => Or.inr (by norm_num))).add (h1.pow 2)))
  have h := this.tendsto 0
  simpa [Real.zero_rpow] using h

lemma root_tendsto {C : ℝ} : Tendsto (fun ε : ℝ => (C*ε)^((1:ℝ)/3)) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous (fun ε : ℝ => (C*ε)^((1:ℝ)/3)) :=
    (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  simpa [Real.zero_rpow] using h1.tendsto 0

set_option maxHeartbeats 1000000 in
/-- **Theorem I.16** from the lemmas of Part I and the inputs of Part H. -/
theorem I_16_of (D : Local) (hd : 2.71 < D.dstar ∧ D.dstar ≤ 8) {CT Ctr c Cβ εH C3 ε3 C5 ε5 C13 ε13 C14 ε14 : ℝ}
    (hε : 0 < εH ∧ 0 < ε3 ∧ 0 < ε5 ∧ 0 < ε13 ∧ 0 < ε14)
    (hC : 0 ≤ C3 ∧ 0 ≤ C5 ∧ 0 ≤ C13 ∧ 0 ≤ C14)
    (hH : HInput D CT Ctr c Cβ εH) (h2 : I_2 D) (h3 : I_3 D Ctr C3 ε3) (h5 : I_5 D CT Ctr c Cβ C5 ε5) (h11 : I_11) (h12 : I_12)
    (h13 : I_13 D Ctr C13 ε13) (h14 : I_14 D Ctr C14 ε14) (h15 : I_15)
    (hcov : ∀ (L : ℕ) (_ : NeZero L) (ε μ : ℝ) (ρ : FOp L), Even L → 4 ≤ L → IsRhoT D L ε μ ρ → TransInvF ρ) :
    I_16 D := by
  obtain ⟨C, ε0, hCp, hε0, B⟩ := bundle D hε hC hH h2 h3 h5 h11 h13 h14 hcov
  have hd2 : (7.344:ℝ) < D.dstar^2 := by nlinarith [hd.1]
  -- zero mode
  have Z : ∀ η > 0, ∃ e > 0, ∀ ε, 0 < ε → ε < e → ∀ (θ : ℝ) (L : ℕ) (_ : NeZero L) (ρL : FOp L) (σ0 σ : SOp L) (z : ℝ),
      Bundle D C ε θ L ρL σ0 σ z → 0.0305 - η - θ ≤ z := by
    intro η hη
    have a1 := (err_tendsto hCp).eventually (gt_mem_nhds hη)
    have a2 := (root_tendsto (C := C)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1e-13))
    obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.mp (a1.and a2)
    refine ⟨e, he, fun ε h0 hl θ L nz ρL σ0 σ z b => ?_⟩
    obtain ⟨b1, b2⟩ := H (show dist ε 0 < e by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hl)
    have := b.mass ((C*ε)^((1:ℝ)/3)) (by positivity) b2.le (cube_root hCp h0).ge
    linarith
  -- large displacements: last sentence of the theorem
  have LD : ∃ (R : ℕ) (e : ℝ), 0 < e ∧ ∀ ε, 0 < ε → ε < e → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L →
      ∀ ρL, IsRhoL D L ε ρL → ∀ y, R ≤ dinf y → 0.21 ≤ corr ρL y := by
    by_contra hcon
    push_neg at hcon
    have hk : ∀ k : ℕ, ∃ (ε : ℝ) (L : ℕ) (_ : NeZero L) (ρL : FOp L) (y : Site L) (σ0 σ : SOp L) (z : ℝ),
        0 < ε ∧ ε < 1/((k:ℝ)+1) ∧ Even L ∧ k ≤ L ∧ k ≤ dinf y ∧ corr ρL y < 0.21 ∧ Bundle D C ε (1/((k:ℝ)+1)) L ρL σ0 σ z := by
      intro k
      have hk0 : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      obtain ⟨ε, h0, hl, H⟩ := hcon k (min ε0 (1/((k:ℝ)+1))) (lt_min hε0 hk0)
      obtain ⟨Λ, HΛ⟩ := B ε h0 (hl.trans_le (min_le_left _ _)) _ hk0
      obtain ⟨L, nz, hev, hL, ρL, hρ, y, hy, hc⟩ := H (Λ + k)
      obtain ⟨σ0, σ, z, b⟩ := HΛ L nz hev (by omega) ρL hρ
      exact ⟨ε, L, nz, ρL, y, σ0, σ, z, h0, hl.trans_le (min_le_right _ _), hev, by omega, hy, hc, b⟩
    choose ε L nz ρL y σ0 σ z p0 p1 p2 p3 p4 p5 b using hk
    have t1 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have tε : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun k => (p0 k).le) (fun k => (p1 k).le) t1
    have tCε : Tendsto (fun k => C * ε k) atTop (𝓝 0) := by simpa using tε.const_mul C
    have key := h15 L nz σ0 y p2 (tendsto_atTop_mono p3 tendsto_id) (fun k => (b k).st) (fun k => (b k).tr) ?_ ?_
      (tendsto_atTop_mono p4 tendsto_id)
    · obtain ⟨e, he, HZ⟩ := Z 0.0001 (by norm_num)
      have q1 := tε.eventually (gt_mem_nhds he)
      have q2 := t1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0001))
      have q3 := tCε.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))
      have q4 := (Metric.tendsto_nhds.mp key) 0.0001 (by norm_num)
      have q5 := eventually_ge_atTop 1
      obtain ⟨k, r1, r2, r3, r4, r5⟩ := (q1.and (q2.and (q3.and (q4.and q5)))).exists
      have hz := HZ (ε k) (p0 k) r1 _ (L k) (nz k) _ _ _ _ (b k)
      have hy : y k ≠ 0 := by
        intro h; have := p4 k; rw [h] at this
        have h0 : dinf (0 : Site (L k)) = 0 := by
          unfold dinf; simp [(rep_eq_zero (0 : ZMod (L k))).mpr rfl]
        omega
      have hr := (abs_le.mp ((b k).read (y k) hy)).1
      rw [dist_zero_right] at r4
      have r4' := (Complex.abs_re_le_norm _).trans r4.le
      rw [Complex.sub_re, Complex.ofReal_re, (b k).zero] at r4'
      have r4'' := (abs_le.mp r4').1
      have hx : 0.0302 ≤ (ex (σ0 k) ((bS (L k) 0)ᴴ * bS (L k) (y k))).re := by linarith
      have := p5 k
      nlinarith
    · have lo : ∀ k, 0 ≤ exc (σ0 k) := by
        intro k
        exact exc_nonneg (b k).st
      exact squeeze_zero lo (fun k => (b k).ex0) tCε
    · intro η hη
      have hcont : Tendsto (fun u : ℝ => C * (u^((2:ℝ)/3) + u^2)) (𝓝 0) (𝓝 0) := by
        have : Continuous (fun u : ℝ => C * (u^((2:ℝ)/3) + u^2)) :=
          continuous_const.mul ((continuous_id.rpow_const (fun _ => Or.inr (by norm_num))).add (continuous_id.pow 2))
        simpa [Real.zero_rpow] using this.tendsto 0
      obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds (half_pos hη)))
      have hu0 : 0 < min (e/2) (1/2) := lt_min (half_pos he) (by norm_num)
      refine ⟨min (e/2) (1/2), hu0, ?_⟩
      have hu := H (y := min (e/2) (1/2)) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; exact (min_le_left _ _).trans_lt (half_lt_self he))
      filter_upwards [t1.eventually (gt_mem_nhds (half_pos hη))] with k hk
      have := (b k).punct _ hu0 (min_le_right _ _)
      linarith
  obtain ⟨R, eR, heR, HR⟩ := LD
  refine ⟨?_, R, eR, heR, fun ε h0 hl a ha => ?_⟩
  · obtain ⟨e, he, HZ⟩ := Z 0.0001 (by norm_num)
    -- threshold: `Cε ≤ 10⁻³`, `Cε ≤ 10⁻²⁶`, `Cε (R+1)² ≤ 10⁻¹²`
    set t := 1e-26 / (C * ((R:ℝ)+1)^2) with ht
    have htp : 0 < t := by positivity
    refine ⟨min ε0 (min e (min eR t)), lt_min hε0 (lt_min he (lt_min heR htp)), fun ε h0 hl => ?_⟩
    simp only [lt_min_iff] at hl
    obtain ⟨l1, l2, l3, l4⟩ := hl
    have hCε : C * ε * ((R:ℝ)+1)^2 < 1e-26 := by
      rw [ht, lt_div_iff₀ (by positivity)] at l4; linarith
    have hR1 : (1:ℝ) ≤ ((R:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R)]
    have hCεp : 0 < C * ε := by positivity
    have hCε' : C * ε < 1e-26 := by nlinarith
    have hCs : C * ε < 0.0001 := hCε'.trans (by norm_num)
    obtain ⟨Λ, HΛ⟩ := B ε h0 l1 0.0001 (by norm_num)
    obtain ⟨ΛR, HΛR⟩ := HR ε h0 l3
    constructor
    · intro a ha
      refine ⟨Λ, fun L nz hev hL ρL hρ => ?_⟩
      obtain ⟨σ0, σ, z, b⟩ := HΛ L nz hev hL ρL hρ
      have hz := HZ ε h0 l2 _ L nz _ _ _ _ b
      have := b.sum
      have hz' : 0.0303 ≤ z := by linarith
      have h9 : 7.344 * z ≤ D.dstar^2 * z := mul_le_mul_of_nonneg_right hd2.le (by linarith)
      linarith
    · intro a ha
      refine ⟨Λ + ΛR + 10^18 + 1000 * R, fun L nz hev hL ρL hρ y => ?_⟩
      obtain ⟨σ0, σ, z, b⟩ := HΛ L nz hev (by omega) ρL hρ
      by_cases hy : y = 0
      · subst hy
        have := b.same
        linarith
      by_cases hyR : R ≤ dinf y
      · have := HΛR L nz hev (by omega) ρL hρ y hyR
        linarith
      · push_neg at hyR
        have hlow := (h12 L nz hev σ (C*ε) y b.sy b.exs hy (by omega) (by omega)).1 hCεp hCε'.le (by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hCεp)]
          have hyR' : (dinf y : ℝ) ≤ (R:ℝ) + 1 := by exact_mod_cast (by omega : dinf y ≤ R + 1)
          have h1 : Real.sqrt (C*ε) * ((R:ℝ)+1) ≤ 1e-6 := by
            rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ (R:ℝ)+1), ← Real.sqrt_mul hCεp.le]
            rw [show (1e-6:ℝ) = Real.sqrt (1e-6^2) by rw [Real.sqrt_sq (by norm_num)]]
            apply Real.sqrt_le_sqrt
            have : (1e-6:ℝ)^2 = 1e-12 := by norm_num
            have h7 : (1e-26:ℝ) ≤ 1e-12 := by norm_num
            linarith
          have := mul_le_mul_of_nonneg_right hyR' (Real.sqrt_nonneg (C*ε))
          linarith)
        rw [b.avg y hy] at hlow
        have hs : ∀ i : Bool × Bool × Bool,
            D.dstar^2 * (ex σ0 ((bS L 0)ᴴ * bS L (sq L i.1 i.2.1 i.2.2 y))).re ≤ corr ρL y + C * ε := by
          intro i
          have hne : sq L i.1 i.2.1 i.2.2 y ≠ 0 := by
            intro h; apply hy
            obtain ⟨a', b', c'⟩ := i
            obtain ⟨y1, y2⟩ := y
            cases a' <;> cases b' <;> cases c' <;> simp [sq, Prod.ext_iff] at h ⊢ <;> tauto
          have h1 := (abs_le.mp (b.read _ hne)).1
          rw [b.sqr] at h1; linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hs i
        rw [← Finset.mul_sum, Finset.sum_const] at hsum
        have hcard : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
        rw [hcard, nsmul_eq_mul] at hsum
        set T := ∑ i : Bool × Bool × Bool, (ex σ0 ((bS L 0)ᴴ * bS L (sq L i.1 i.2.1 i.2.2 y))).re
        have hT : 0.1096 ≤ T := by linarith
        have h2 : 7.344 * T ≤ D.dstar^2 * T := mul_le_mul_of_nonneg_right hd2.le (by linarith)
        have h8 : ((8:ℕ):ℝ) = 8 := by norm_num
        rw [h8] at hsum
        linarith
  · obtain ⟨Λ, H⟩ := HR ε h0 hl
    exact ⟨Λ, fun L nz hev hL ρL hρ y hy => ha.le.trans (H L nz hev hL ρL hρ y hy)⟩

#print axioms I_16_of
end FH.HI
