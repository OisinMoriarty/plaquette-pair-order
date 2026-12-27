/-
FH.HX_A1h: Lemma A.1, items 1 and 2: from the exact ground vectors of `FH.A.Loc.OK` to the one-plaquette part of `Local.Good`, with the distance
to the certified approximate vectors.
-/
import FH.HX_A1g

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR
open T hiding ev

section pert
variable {n : Type} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1600000 in
/-- an exact eigenvector is close to an approximate one if the rest of the spectrum is far -/
theorem near {h : Matrix n n ℂ} (hh : Herm h) {U : Vec n → Prop} {e E δ : ℝ} {x v : Vec n}
    (A : ∀ w, U w → (e + 0.01804) * ‖w‖^2 ≤ (ev w h).re + ‖(inner ℂ x w : ℂ)‖^2) (Uv : U v) (Us : ∀ c : ℂ, U (v - c • x))
    (r : ‖act h x - (e:ℂ) • x‖ ≤ δ) (n1 : |‖x‖^2 - 1| ≤ δ) (nv : ‖v‖ = 1) (hv : act h v = (E:ℂ) • v) (mn : E * ‖x‖^2 ≤ (ev x h).re)
    (im : (inner ℂ x v : ℂ).im = 0) (d0 : 0 < δ) (d1 : δ ≤ 1e-9) :
    |E - e| ≤ 8 * δ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖v - (σ:ℂ) • x‖ ≤ 800 * δ := by
  set ρ := act h x - (e:ℂ) • x with hρ
  have hx : act h x = (e:ℂ) • x + ρ := by rw [hρ]; abel
  set a := (inner ℂ x v : ℂ).re with ha
  have ia : (inner ℂ x v : ℂ) = (a:ℂ) := Complex.ext rfl (by simpa using im)
  set m := ‖x‖^2 with hm
  obtain ⟨m1, m2⟩ := abs_le.mp n1
  have xn := norm_nonneg x
  have x1 : ‖x‖ ≤ 1.1 := by by_contra hc; push_neg at hc; nlinarith
  have im' : (inner ℂ x x : ℂ) = (m:ℂ) := by rw [inner_self_eq_norm_sq_to_K, hm]; push_cast; rfl
  have m0 : 0 < m := by linarith
  -- 1
  have s1 : E - e ≤ 2 * δ := by
    have : (ev x h).re = e * m + (inner ℂ x ρ : ℂ).re := by unfold ev; rw [hx, inner_add_right, inner_smul_right, im', Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have c := (Complex.re_le_norm _).trans (norm_inner_le_norm x ρ)
    have : ‖x‖ * ‖ρ‖ ≤ 1.1 * δ := by gcongr
    by_contra hc; push_neg at hc; nlinarith
  -- 2
  have s2 : 0.13 ≤ |a| := by
    have h1 := A v Uv
    have : (ev v h).re = E := by unfold ev; rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, nv]; simp
    rw [this, ia, nv, Complex.norm_real, Real.norm_eq_abs] at h1
    by_contra hc; push_neg at hc; nlinarith [abs_nonneg a]
  have s3 : |E - e| ≤ 8 * δ := by
    have h1 : (inner ℂ ρ v : ℂ) = (((E - e) * a : ℝ):ℂ) := by
      rw [hρ, inner_sub_left, inner_act_left, show hᴴ = h from hh, hv, inner_smul_right, inner_smul_left, ia, Complex.conj_ofReal]; push_cast; ring
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ρ v
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, nv, mul_one] at h2
    by_contra hc; push_neg at hc; nlinarith [abs_nonneg (E - e)]
  have a1 : |a| ≤ 1.1 := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) x v; rw [ia, Complex.norm_real, Real.norm_eq_abs, nv, mul_one] at h2; linarith
  -- 4
  set α := a / m with hα
  have αm : α * m = a := by rw [hα]; field_simp
  have α1 : |α| ≤ 1.25 := by rw [hα, abs_div, abs_of_pos m0, div_le_iff₀ m0]; linarith
  set w := v - (α:ℂ) • x with hw
  have xw : (inner ℂ x w : ℂ) = 0 := by rw [hw, inner_sub_right, inner_smul_right, ia, im', ← Complex.ofReal_mul, αm, sub_self]
  have wx : (inner ℂ w x : ℂ) = 0 := by rw [← inner_conj_symm, xw, map_zero]
  have hw2 : act h w = (E:ℂ) • w + (α:ℂ) • (((E - e : ℝ):ℂ) • x - ρ) := by
    rw [hw, sub_eq_add_neg, ← neg_smul, act_vadd, act_vsmul, hv, hx]; push_cast; module
  have e1 : (ev w h).re = E * ‖w‖^2 - α * (inner ℂ w ρ : ℂ).re := by
    unfold ev; rw [hw2, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right w (((E - e : ℝ):ℂ) • x) ρ, inner_smul_right, wx, inner_self_eq_norm_sq_to_K]
    simp; norm_cast
  have wn := norm_nonneg w
  have s4 : ‖w‖ ≤ 100 * δ := by
    have h1 := A w (Us _)
    rw [xw, norm_zero, e1] at h1
    have h2 : |α * (inner ℂ w ρ : ℂ).re| ≤ 1.25 * (‖w‖ * δ) := by
      rw [abs_mul]; have := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) w ρ)
      have h3 : ‖w‖ * ‖ρ‖ ≤ ‖w‖ * δ := by gcongr
      exact mul_le_mul α1 (this.trans h3) (abs_nonneg _) (by norm_num)
    have h4 := (abs_le.mp h2).1
    have h5 : (0.01804 - 2 * δ) * ‖w‖^2 ≤ 1.25 * (‖w‖ * δ) := by
      have := mul_le_mul_of_nonneg_right s1 (sq_nonneg ‖w‖)
      linarith
    by_contra hc; push_neg at hc
    have w0 : 0 < ‖w‖ := by linarith
    have : (0.01804 - 2 * δ) * ‖w‖ ≤ 1.25 * δ := by
      have : ((0.01804 - 2 * δ) * ‖w‖) * ‖w‖ ≤ (1.25 * δ) * ‖w‖ := by
        rw [show ((0.01804 - 2 * δ) * ‖w‖) * ‖w‖ = (0.01804 - 2 * δ) * ‖w‖^2 by ring, show (1.25 * δ) * ‖w‖ = 1.25 * (‖w‖ * δ) by ring]; exact h5
      exact le_of_mul_le_mul_right this w0
    have h7 := mul_le_mul_of_nonneg_right (show (0.018:ℝ) ≤ 0.01804 - 2 * δ by linarith) wn
    linarith
  -- 5
  have s5 : ‖w‖^2 + α^2 * m = 1 := by
    have h1 : v = w + (α:ℂ) • x := by rw [hw]; abel
    have h2 : (inner ℂ v v : ℂ) = ((‖w‖^2 + α^2 * m : ℝ):ℂ) := by
      rw [h1, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, wx, xw, im', inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]; push_cast
      simp; ring
    rw [inner_self_eq_norm_sq_to_K, nv] at h2
    have := congrArg Complex.re h2; rw [Complex.ofReal_re] at this; rw [← this]; simp
  have w2 : ‖w‖^2 ≤ δ := by
    have h1 : ‖w‖^2 ≤ (100 * δ)^2 := pow_le_pow_left₀ wn s4 2
    have h2 := mul_le_mul_of_nonneg_left d1 d0.le
    linarith
  have s6 : |α^2 - 1| ≤ 3 * δ := by
    have : α^2 ≤ 1.6 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg α) α1 2).trans (by norm_num)
    have h3 : |α^2 * (m - 1)| ≤ 1.6 * δ := by rw [abs_mul, abs_of_nonneg (sq_nonneg α)]; exact mul_le_mul this n1 (abs_nonneg _) (by norm_num)
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    rw [abs_le]; have h6 : α^2 * (m - 1) = α^2 * m - α^2 := by ring
    have h7 := sq_nonneg ‖w‖
    constructor <;> linarith
  refine ⟨s3, if 0 ≤ α then 1 else -1, by split_ifs <;> simp, ?_⟩
  have s7 : |α - (if 0 ≤ α then 1 else -1)| ≤ 3 * δ := by
    refine le_trans ?_ s6
    split_ifs with h0
    · rw [show α^2 - 1 = (α - 1) * (α + 1) by ring, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
    · push_neg at h0; rw [show α^2 - 1 = (α - -1) * (α - 1) by ring, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonpos (by linarith)]; linarith)
  have e2 : v - (((if 0 ≤ α then 1 else -1 : ℝ)):ℂ) • x = w + ((α - (if 0 ≤ α then 1 else -1) : ℝ):ℂ) • x := by rw [hw]; push_cast; module
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have : |α - (if 0 ≤ α then 1 else -1)| * ‖x‖ ≤ 3 * δ * 1.1 := mul_le_mul s7 x1 xn (by linarith)
  linarith
end pert

/-! ## Transport of `FH.A.Loc.OK` -/
/-- supported on `N` electrons -/
def SN (N : ℕ) (w : Vec U1) : Prop := ∀ s, w s ≠ 0 → nocc (s ()) = N
def SNs (N : ℕ) : Submodule ℂ (Vec U1) where
  carrier := {w | SN N w}
  zero_mem' := fun s h => absurd rfl h
  add_mem' := fun {v w} hv hw s h => by
    by_cases h1 : v s = 0
    · exact hw s (fun h2 => h (by show v s + w s = 0; rw [h1, h2, add_zero]))
    · exact hv s h1
  smul_mem' := fun c v hv s h => hv s (fun h1 => h (by show c * v s = 0; rw [h1, mul_zero]))
def tw (b : Finset (Unit × LMode) → ℂ) : Vec U1 := WithLp.toLp 2 fun s => b (cfg.symm s)
def twi (v : Vec U1) : Finset (Unit × LMode) → ℂ := fun T => v (cfg T)
lemma tw_twi (v : Vec U1) : tw (twi v) = v := by ext s; show v (cfg (cfg.symm s)) = v s; rw [Equiv.apply_symm_apply]
lemma twi_tw (b) : twi (tw b) = b := by funext T; simp [twi, tw]
lemma act_tw (A : Matrix U1 U1 ℂ) (b : Finset (Unit × LMode) → ℂ) : act A (tw b) = tw (tr A *ᵥ b) := by
  ext s; rw [act_apply]
  show _ = ∑ T, A (cfg (cfg.symm s)) (cfg T) * b T
  rw [Equiv.apply_symm_apply, ← Equiv.sum_comp cfg]
  exact Finset.sum_congr rfl fun T _ => by simp [tw]
lemma tr_h0 : tr (hRaw o1 ()) = FH.A.hraw FH.A.lU () := by
  have c : ∀ m : LMode, tr (cOp o1 () m) = FH.A.cc FH.A.lU () m.1 m.2 := fun m => tr_c o1 (fun _ _ _ => rfl) () m
  unfold hRaw FH.A.hraw FH.A.nn
  rw [tr_add, tr_neg, tr_smul, tr_sum, tr_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tr_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tr_add, tr_star, tr_mul, tr_star, c, c, conjTranspose_mul, conjTranspose_conjTranspose]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tr_mul, tr_mul, tr_mul, tr_star, tr_star, c, c]
lemma card_cfg (T : Finset (Unit × LMode)) : nocc (cfg T ()) = T.card := by
  unfold nocc; symm
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [cfg_apply, decide_eq_true_eq]; exact hp
  · rintro ⟨⟨⟩, p⟩ _ ⟨⟨⟩, q⟩ _ e; rw [show p = q from e]
  · intro m hm; rw [Finset.mem_filter, cfg_apply, decide_eq_true_eq] at hm; exact ⟨((), m), hm.2, rfl⟩
lemma eig_tw (N : ℕ) (E : ℝ) (b : Finset (Unit × LMode) → ℂ) : b ∈ FH.A.eig (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) E ↔ SN N (tw b) ∧ act (hRaw o1 ()) (tw b) = (E:ℂ) • tw b := by
  rw [act_tw, tr_h0]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, congrArg tw h2⟩
    have := h1 _ hs; rw [← card_cfg, Equiv.apply_symm_apply] at this; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT => ?_, ?_⟩
    · have := h1 (cfg T) (by show b (cfg.symm (cfg T)) ≠ 0; rwa [Equiv.symm_apply_apply]); rw [← card_cfg]; exact this
    · have := congrArg twi h2; rw [twi_tw] at this; rw [this]; exact twi_tw ((E:ℂ) • b)
lemma cc2_nocc (s : U1) : cc2 s = (nup (s ()), ndn (s ())) := by unfold cc2 cnt; simp
lemma nocc_ud (s : Loc) : nocc s = nup s + ndn s := by
  rw [nocc_sum]; unfold nup ndn; rw [Finset.card_filter, Finset.card_filter, s4, s4]
  have h : ∀ k < 8, md k = (((k/2:ℕ):ZMod 4), k % 2 == 0) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [show md 0 = (0,true) by decide, show md 1 = (0,false) by decide, show md 2 = (1,true) by decide, show md 3 = (1,false) by decide, show md 4 = (2,true) by decide, show md 5 = (2,false) by decide, show md 6 = (3,true) by decide, show md 7 = (3,false) by decide]
  ring
lemma h0_inv (N : ℕ) : Inv (SNs N) (hRaw o1 ()) := by
  intro v hv s hs
  rw [act_apply] at hs
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have h1 := (hRaw_cons o1 ()).entry (left_ne_zero_of_mul ht)
  have h2 := hv t (right_ne_zero_of_mul ht)
  rw [cc2_nocc, cc2_nocc, Prod.mk.injEq] at h1
  rw [nocc_ud, h1.1, h1.2, ← nocc_ud]; exact h2
/-- the lowest eigenvalue is the minimum of the form -/
lemma minp {N : ℕ} {E : ℝ} (h : FH.A.Lowest (FH.A.hraw FH.A.lU ()) (FH.A.nsec N) E) (w : Vec U1) (hw : SN N w) : E * ‖w‖^2 ≤ (ev w (hRaw o1 ())).re := by
  by_cases h0 : SNs N = ⊥
  · have : w ∈ SNs N := hw
    rw [h0, Submodule.mem_bot] at this; subst this; unfold ev; simp
  · obtain ⟨l, v, h1, h2, h3, h4⟩ := low_eig (hRaw_herm o1 ()) (h0_inv N) h0
    have : E ≤ l := h.2 ⟨twi v, (eig_tw N l _).mpr (by rw [tw_twi]; exact ⟨h1, h3⟩), fun h0 => by
      have := congrArg tw h0; rw [tw_twi] at this; rw [this] at h2
      have h00 : tw 0 = 0 := rfl
      rw [h00, norm_zero] at h2; exact zero_ne_one h2⟩
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans (h4 w hw)
end FH.HX
#print axioms FH.HX.near
#print axioms FH.HX.minp
