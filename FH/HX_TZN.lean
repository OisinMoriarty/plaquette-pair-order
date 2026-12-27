/-
FH.HX_TZN: failures are rare in a minimiser (`fail_le`), and each removed edge changes the ground energy by at most a constant (`edge_cmp`).
-/
import FH.HX_TZM

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section L
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn)
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
/-! ### one-site fields -/
def sd : Matrix Loc Loc ℂ := diagonal fun s : Loc => (((nup s : ℝ) - ndn s : ℝ) : ℂ)
def qd : Matrix Loc Loc ℂ := diagonal fun s : Loc => ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ)
lemma nb4 (t : Loc) : (nup t : ℝ) ≤ 4 ∧ (ndn t : ℝ) ≤ 4 ∧ (0:ℝ) ≤ nup t ∧ (0:ℝ) ≤ ndn t := by
  have a1 : nup t ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have a2 : ndn t ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
  exact ⟨by exact_mod_cast a1, by exact_mod_cast a2, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
lemma sd_le : opN sd ≤ 4 := opN_diag (by norm_num) fun t => by obtain ⟨a, b, c, d⟩ := nb4 t; rw [abs_le]; constructor <;> linarith
lemma qd_le : opN qd ≤ 3 := opN_diag (by norm_num) fun t => by obtain ⟨a, b, c, d⟩ := nb4 t; rw [abs_le]; constructor <;> linarith
lemma fl_eq (μ u : ℝ) : fl μ u = ((-μ:ℝ):ℂ) • qd + ((-u:ℝ):ℂ) • sd := by
  unfold fl qd sd; rw [← diagonal_smul, ← diagonal_smul, diagonal_add]; congr 1; funext s; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
include hD in
lemma sd_q : sd = qloc D * sd * qloc D := by
  have z : ∀ s, (((nup s : ℝ) - ndn s : ℝ) : ℂ) * D.v2 s = 0 ∧ (((nup s : ℝ) - ndn s : ℝ) : ℂ) * D.v4 s = 0 := fun s => by
    constructor
    · by_cases h : D.v2 s = 0
      · rw [h]; simp
      · obtain ⟨a, b⟩ := hD.two s h; rw [a, b]; simp
    · by_cases h : D.v4 s = 0
      · rw [h]; simp
      · obtain ⟨a, b⟩ := hD.four s h; rw [a, b]; simp
  have a : sd * (kb D.v2 D.v2 + kb D.v4 D.v4) = 0 := by
    ext s t; unfold sd; rw [diagonal_mul, Matrix.add_apply, Matrix.zero_apply]; unfold kb
    linear_combination (D.v2 t : ℂ) * (z s).1 + (D.v4 t : ℂ) * (z s).2
  have b : (kb D.v2 D.v2 + kb D.v4 D.v4) * sd = 0 := by
    ext s t; unfold sd; rw [mul_diagonal, Matrix.add_apply, Matrix.zero_apply]; unfold kb
    linear_combination (D.v2 s : ℂ) * (z t).1 + (D.v4 s : ℂ) * (z t).2
  unfold qloc; rw [sub_mul, one_mul, b, sub_zero, mul_sub, mul_one, a, sub_zero]
include hD in
lemma fl_low (μ u : ℝ) (x : S) (w : Vec (S → Loc)) : -(3 * |μ| * ‖w‖^2 + 4 * |u| * Nf D x w) ≤ (ev w (HI.emb x (fl μ u) : MM)).re := by
  have a := (re_ev_le w (HI.emb x qd : MM)).trans (mul_le_mul_of_nonneg_right ((opN_emb x qd).trans qd_le) (sq_nonneg _))
  have b : |(ev w (HI.emb x sd : MM)).re| ≤ 4 * Nf D x w := by
    have : ev w (HI.emb x sd : MM) = ev (act (D.qF x) w) (HI.emb x sd) := by
      nth_rewrite 1 [sd_q hD]; rw [← emb_mul, ← emb_mul, ← qF_emb hD]; unfold ev; rw [act_mul, act_mul, inner_act_left, qF_star]
    rw [this]; exact (re_ev_le _ _).trans (mul_le_mul_of_nonneg_right ((opN_emb x sd).trans sd_le) (sq_nonneg _))
  have e : (ev w (HI.emb x (fl μ u) : MM)).re = -(μ * (ev w (HI.emb x qd : MM)).re) - u * (ev w (HI.emb x sd : MM)).re := by
    rw [fl_eq, emb_add, emb_smul, emb_smul, ev_add', ev_smul', ev_smul', Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
  have a1 := mul_le_mul_of_nonneg_left a (abs_nonneg μ); have b1 := mul_le_mul_of_nonneg_left b (abs_nonneg u)
  rw [← abs_mul] at a1 b1; have a2 := (abs_le.mp a1).2; have b2 := (abs_le.mp b1).2
  rw [e]; linarith
include hD in
lemma Nf_ev (x : S) (w : Vec (S → Loc)) : (ev w (D.qF x)).re = Nf D x w := by
  unfold Nf; rw [← ev_self, qF_star, qF_sq hD]
/-! ### the channel -/
lemma ev_act (k T : MM) (v : Vec (S → Loc)) : ev (act k v) T = ev v (kᴴ * T * k) := by unfold ev; rw [inner_act_left, ← act_mul, ← act_mul, mul_assoc]
/-- a channel at `x` that resets the site to `|2⟩` -/
structure Chn (D : Local) (o : S → ℕ) (x : S) (k : Loc → MM) (p : Loc → Bool) : Prop where
  al : ∀ α, Al o {x} (p α) (k α)
  ox : ∀ O, ∑ α, (k α)ᴴ * HI.emb x O * k α = m2 D O • 1
  uu : ∑ α, (k α)ᴴ * k α = 1
include hD in
lemma chn_ex (o : S → ℕ) (x : S) : ∃ k p, Chn D o x k p := by
  obtain ⟨k, p, h1, h2⟩ := krs hD o x
  refine ⟨k, p, h1, h2, ?_⟩
  have := h2 1; rw [m2_1 hD, one_smul] at this; rw [← this]; exact Finset.sum_congr rfl fun α _ => by rw [emb_one, mul_one]
section ch
variable {x : S} {k : Loc → Matrix (S → Loc) (S → Loc) ℂ} {p : Loc → Bool} (h : Chn D o x k p) (v : Vec (S → Loc))
include h
lemma Chn.nrm : ∑ α, ‖act (k α) v‖^2 = ‖v‖^2 := by
  have : ∑ α, (ev v ((k α)ᴴ * k α)).re = ‖v‖^2 := by rw [← Complex.re_sum, ← ev_sum', h.uu, ev_1', Complex.ofReal_re]
  rw [← this]; exact Finset.sum_congr rfl fun α _ => (ev_self _ _).symm
lemma Chn.le1 (α : Loc) : opN (k α) ≤ 1 := opN_le zero_le_one fun w => by
  rw [one_mul]; refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [← h.nrm w]; exact Finset.single_le_sum (f := fun α => ‖act (k α) w‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
include ho in
lemma Chn.out {Y : Finset S} (hx : x ∉ Y) {T : MM} (hT : Al o Y false T) : ∑ α, ev (act (k α) v) T = ev v T := by
  have : ∀ α, ev (act (k α) v) T = ev v (T * ((k α)ᴴ * k α)) := fun α => by
    rw [ev_act]; congr 1
    rw [← hT.comm ho (Finset.disjoint_singleton_right.mpr hx) (h.al α).star, mul_assoc]
  simp only [this]; rw [← ev_sum', ← Finset.mul_sum, h.uu, mul_one]
lemma Chn.inn (hv : ‖v‖ = 1) (O : Matrix Loc Loc ℂ) : ∑ α, ev (act (k α) v) (HI.emb x O) = m2 D O := by
  simp only [ev_act]; rw [← ev_sum', h.ox, ev_smul', ev_1', hv]; simp
lemma Chn.pert (hv : ‖v‖ = 1) {T : MM} {c : ℝ} (hc : ∀ α, opN (brk T (k α)) ≤ c) : |(∑ α, ev (act (k α) v) T).re - (ev v T).re| ≤ Fintype.card Loc * c := by
  have e : ∑ α, ev (act (k α) v) T - ev v T = ∑ α, ev v ((k α)ᴴ * brk T (k α)) := by
    have : ev v T = ∑ α, ev v ((k α)ᴴ * k α * T) := by rw [← ev_sum', ← Finset.sum_mul, h.uu, one_mul]
    rw [this, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [ev_act, ← ev_sub']; congr 1; unfold brk; noncomm_ring
  rw [← Complex.sub_re, e]; refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ]; refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  refine (ev_opN _ _).trans ?_; rw [hv, one_pow, mul_one]
  have c1 : opN (k α)ᴴ ≤ 1 := (opN_star_le _).trans (h.le1 α)
  exact (opN_mul _ _).trans ((mul_le_of_le_one_left (opN_nonneg _) c1).trans (hc α))
end ch
/-! ### the generator -/
lemma osl_Al (hD : D.Good) (ε μ u : ℝ) (x : S) : Al o {x} false (HI.emb x (osl D ε μ u) : MM) := by
  unfold osl fl; rw [emb_add, emb_smul]
  refine .add (.smul _ ?_) (.emb (ev_diag _) (Finset.mem_singleton_self x))
  rw [← hx_emb (o := o)]; exact Al.hx x (Finset.mem_singleton_self x)
lemma te_Al (ε : ℝ) (e : I) : Al o (gs2 fs sn e) false (te D o fs sn ε e) := .smul _ (gW_Al e)
include hD in
lemma LK_h {ε : ℝ} (e0 : ε ≠ 0) (μ u γ : ℝ) (K : Finset I) : Herm (LK D o fs sn ε μ u γ K) ∧ gE D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ = gs (LK D o fs sn ε μ u γ K) := by
  obtain ⟨U, h1, h2, h3⟩ := LK_eq (o := o) (fs := fs) (sn := sn) hD e0 μ u γ K
  constructor
  · have h := gK_h D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ
    have : LK D o fs sn ε μ u γ K = Uᴴ * gK D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ * U := by
      rw [h3]; unfold cj; calc _ = (Uᴴ * U) * LK D o fs sn ε μ u γ K * (Uᴴ * U) := by rw [h2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [this]; unfold Herm; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, mul_assoc]
  · unfold gE; rw [h3, gs_cj h1 h2]
/-- constants -/
def cM (D : Local) : ℝ := 64 * wc' D / (D.aStar * D.g) + 1
def cR (D : Local) : ℝ := 3 * (3 + Fintype.card Loc * cc3D D + 8 * (wc' D / D.aStar) * cM D) / D.g
def cE (D : Local) : ℝ := wc' D / D.aStar * (cM D + 4 * cR D / cM D) + cc4D D
include hD in
lemma g_ps : 0 < D.g := by unfold Local.g; have := aStar_pos hD; positivity
include hD in
lemma cM_ps : 1 ≤ cM D := by have := g_ps hD; have := aStar_pos hD; have := wc_nn D; unfold cM; have : 0 ≤ 64 * wc' D / (D.aStar * D.g) := by positivity
                             linarith
include hD in
lemma cR_nn : 0 ≤ cR D := by have := g_ps hD; have := aStar_pos hD; have := wc_nn D; have := cM_ps hD; have := cc3n hD; have : 0 ≤ cM D := by linarith
                             unfold cR; positivity
include hD ho hG in
lemma te_rle {ε r : ℝ} (e0 : 0 < ε) (e : I) {w : Vec (S → Loc)} (hw : ‖w‖ = 1) (hr : ∀ y, Nf D y w ≤ r) : |(ev w (te D o fs sn ε e)).re| ≤ wc' D / D.aStar * (cM D + 4 * r / (cM D * ε^2)) := by
  have m1 := cM_ps hD; have m0 : 0 < cM D := by linarith
  have a0 := aStar_pos hD; have w0 := wc_nn D
  refine (te_le hD ho hG e0 m0 e w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hw, one_pow, mul_one]
  have : 2 * (Nf D (fs e) w + Nf D (sn e) w) ≤ 4 * r := by linarith [hr (fs e), hr (sn e)]
  exact add_le_add_left (div_le_div_of_nonneg_right this (by positivity)) _
variable {ε μ u γ : ℝ}
/-- the range of the parameters -/
structure Rng (D : Local) (ε μ u γ : ℝ) : Prop where
  s : Sml D ε
  e0 : 0 < ε
  mm : |μ| ≤ 1
  g0 : 0 ≤ γ
  g1 : γ ≤ 1
  hu : |u| ≤ D.g / (64 * ε^2)
include hD ho hG in
/-- **failures are rare in a minimiser** -/
theorem fail_le (hR : Rng D ε μ u γ) (K : Finset I) {v : Vec (S → Loc)} (hv : ‖v‖ = 1) (he : act (LK D o fs sn ε μ u γ K) v = (gs (LK D o fs sn ε μ u γ K) : ℂ) • v) (y : S) :
    Nf D y v ≤ cR D * ε^2 := by
  set L := LK D o fs sn ε μ u γ K with hL
  have e0 := hR.e0; have g0 := g_ps hD; have a0 := aStar_pos hD; have w0 := wc_nn D
  have m1 := cM_ps hD; have m0 : 0 < cM D := by linarith
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun x : S => Nf D x v) ⟨y, Finset.mem_univ y⟩
  set r := Nf D x v with hr
  have r0 : 0 ≤ r := sq_nonneg _
  refine (hx y (Finset.mem_univ y)).trans ?_
  obtain ⟨k, p, h⟩ := chn_ex hD o x
  have evL : (ev v L).re = gs L := by unfold ev; rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  have low : gs L ≤ (∑ α, ev (act (k α) v) L).re := by
    rw [Complex.re_sum]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => form_ge_gs L (act (k α) v)
    rwa [← Finset.mul_sum, h.nrm v, hv, one_pow, mul_one] at this
  have nf : ∀ z, ∑ α, Nf D z (act (k α) v) ≤ r := fun z => by
    have e : ∑ α, Nf D z (act (k α) v) = (∑ α, ev (act (k α) v) (D.qF z)).re := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun α _ => (Nf_ev hD _ _).symm
    rw [e]; by_cases hz : z = x
    · subst hz; rw [qF_emb hD, h.inn v hv, m2_q hD]; exact r0
    · have : Al o {z} false (D.qF z : MM) := by
        have t := Al.emb (o := o) (O := qloc D) (X := {z}) (x := z) (ev_qloc hD) (Finset.mem_singleton_self z)
        rwa [← qF_emb hD] at t
      rw [h.out ho v (by rw [Finset.mem_singleton]; exact fun e => hz e.symm) this, Nf_ev hD]; exact hx z (Finset.mem_univ z)
  -- terms
  have split : ∀ w, (ev w L).re = ∑ z, (ev w (HI.emb z (osl D ε μ u) : MM)).re + ∑ e ∈ K, (ev w (te D o fs sn ε e)).re - (ev w (DK D o fs sn γ ε K)).re := fun w => by
    rw [hL]; unfold LK; rw [ev_sub', ev_add', ev_sum', ev_sum', Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.re_sum]
  have t1 : ∑ α, ∑ z, (ev (act (k α) v) (HI.emb z (osl D ε μ u) : MM)).re = ∑ z, (ev v (HI.emb z (osl D ε μ u) : MM)).re - (ev v (HI.emb x (osl D ε μ u) : MM)).re := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_erase_eq_sub (Finset.mem_univ x), ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    rw [← Complex.re_sum (f := fun α => ev (act (k α) v) (HI.emb x (osl D ε μ u) : MM)), h.inn v hv, m2_osl hD, Complex.zero_re, add_zero]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Complex.re_sum, h.out ho v (by rw [Finset.mem_singleton]; exact fun e => (Finset.mem_erase.mp hz).1 e.symm) (osl_Al hD ε μ u z)]
  have t2 : ∑ α, ∑ e ∈ K, (ev (act (k α) v) (te D o fs sn ε e)).re - ∑ e ∈ K, (ev v (te D o fs sn ε e)).re ≤ 4 * (wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2))) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := K), ← Finset.sum_sub_distrib]
    have : ∑ e ∈ K, (∑ α, (ev (act (k α) v) (te D o fs sn ε e)).re - (ev v (te D o fs sn ε e)).re) = ∑ e ∈ K.filter (fun e => x ∈ gs2 fs sn e), (∑ α, (ev (act (k α) v) (te D o fs sn ε e)).re - (ev v (te D o fs sn ε e)).re) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hn => ?_
      rw [← Complex.re_sum, h.out ho v (fun q => hn (Finset.mem_filter.mpr ⟨he, q⟩)) (te_Al ε e), sub_self]
    rw [this]
    have cd : (K.filter (fun e => x ∈ gs2 fs sn e)).card ≤ 4 := (Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩).trans (hG.deg x)
    have b0 : 0 ≤ wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2)) := by positivity
    have b := Finset.sum_le_card_nsmul (K.filter (fun e => x ∈ gs2 fs sn e)) (fun e => ∑ α, (ev (act (k α) v) (te D o fs sn ε e)).re - (ev v (te D o fs sn ε e)).re) (wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2))) fun e _ => by
      have b1 := (abs_le.mp (te_rle hD ho hG e0 e hv (r := r) fun z => hx z (Finset.mem_univ z))).1
      have b2 : ∑ α, (ev (act (k α) v) (te D o fs sn ε e)).re ≤ wc' D / D.aStar * (cM D + 4 * r / (cM D * ε^2)) := by
        have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => (le_abs_self _).trans (te_le hD ho hG e0 m0 e (act (k α) v))
        refine this.trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h.nrm v, hv, one_pow, mul_one, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _) (by positivity)
        linarith [nf (fs e), nf (sn e)]
      have e3 : wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2)) = 2 * (wc' D / D.aStar * (cM D + 4 * r / (cM D * ε^2))) := by ring
      dsimp only; rw [e3]; linarith
    refine b.trans ?_; rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cd) b0
  have t3 := h.pert v hv (T := DK D o fs sn γ ε K) (c := cc3D D * 1) fun α => DK_loc hD ho hG hR.s hR.g0 hR.g1 K (X := {x}) (by simp) (h.al α) (h.le1 α) hR.s.p le_rfl
  have sm := low; rw [Complex.re_sum] at sm; simp only [split] at sm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, t1, ← Complex.re_sum (f := fun α => ev (act (k α) v) (DK D o fs sn γ ε K)), ← evL, split v] at sm
  have t3' := (abs_le.mp t3).1
  have key : (ev v (HI.emb x (osl D ε μ u) : MM)).re ≤ 4 * (wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2))) + Fintype.card Loc * (cc3D D * 1) := by linarith
  -- lower bound on site
  have os : D.g / ε^2 * r - 3 - 4 * (D.g / (64 * ε^2)) * r ≤ (ev v (HI.emb x (osl D ε μ u) : MM)).re := by
    unfold osl; rw [emb_add, emb_smul, ← hx_emb (o := o), ev_add', ev_smul', Complex.add_re, Complex.re_ofReal_mul]
    have a := hx_gap hD (o := o) x v; rw [Nf_ev hD] at a
    have b := fl_low hD μ u x v; rw [hv, one_pow, mul_one] at b
    have a1 := mul_le_mul_of_nonneg_left a (show 0 ≤ (D.aStar * ε^2)⁻¹ by positivity)
    have e : (D.aStar * ε^2)⁻¹ * (0.018 * Nf D x v) = D.g / ε^2 * r := by unfold Local.g; rw [hr]; field_simp
    rw [e] at a1
    have c := mul_le_mul_of_nonneg_right hR.hu r0
    linarith [hR.mm]
  -- arithmetic
  have M1 : 32 * (wc' D / D.aStar) / cM D ≤ D.g / 2 := by
    rw [div_le_iff₀ m0]; unfold cM
    have : D.g / 2 * (64 * wc' D / (D.aStar * D.g) + 1) = 32 * (wc' D / D.aStar) + D.g / 2 := by field_simp; ring
    rw [this]; linarith
  have M2 : 4 * (wc' D / D.aStar * (8 * r / (cM D * ε^2))) ≤ D.g / 2 * (r / ε^2) := by
    have : 4 * (wc' D / D.aStar * (8 * r / (cM D * ε^2))) = 32 * (wc' D / D.aStar) / cM D * (r / ε^2) := by field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_right M1 (by positivity)
  set q := r / ε^2 with hq
  have q0 : 0 ≤ q := by positivity
  have f1 : D.g / ε^2 * r = D.g * q := by rw [hq]; ring
  have f2 : 4 * (D.g / (64 * ε^2)) * r = D.g * q / 16 := by rw [hq]; field_simp; ring
  rw [f1, f2] at os
  have c0 := cc3n hD
  have fin : D.g * q / 2 ≤ 3 + Fintype.card Loc * cc3D D + 8 * (wc' D / D.aStar) * cM D + D.g * q / 16 := by
    have : 4 * (wc' D / D.aStar * (2 * cM D + 8 * r / (cM D * ε^2))) = 8 * (wc' D / D.aStar) * cM D + 4 * (wc' D / D.aStar * (8 * r / (cM D * ε^2))) := by ring
    rw [this] at key; linarith
  have q1 : q ≤ cR D := by
    unfold cR; rw [le_div_iff₀ g0]; nlinarith [mul_nonneg g0.le q0]
  have : r = q * ε^2 := by rw [hq]; field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right q1 (sq_nonneg _)
lemma cE_nn (hD : D.Good) : 0 ≤ cE D := by
  have := cR_nn hD; have := aStar_pos hD; have := wc_nn D; have := cM_ps hD; have := cc4n hD; have : 0 < cM D := by linarith
  unfold cE; positivity
include hD ho hG in
/-- testing `L_J` with the minimiser of `L_K`, or the converse -/
lemma edge_one (hR : Rng D ε μ u γ) {J K : Finset I} (hJ : J ⊆ K) {A B : Finset I} (hA : A = K ∧ B = J ∨ A = J ∧ B = K) :
    gs (LK D o fs sn ε μ u γ B) ≤ gs (LK D o fs sn ε μ u γ A) + cE D * (K \ J).card := by
  haveI : Nonempty (S → Loc) := ⟨fun _ _ => false⟩
  obtain ⟨v, hv, he⟩ := low_vec (LK_h (o := o) (fs := fs) (sn := sn) hD hR.e0.ne' μ u γ A).1
  have hf := fail_le hD ho hG hR A hv he
  have evL : (ev v (LK D o fs sn ε μ u γ A)).re = gs (LK D o fs sn ε μ u γ A) := by unfold ev; rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  have t := gs_le (LK D o fs sn ε μ u γ B) v hv
  have e0 := hR.e0
  have d : LK D o fs sn ε μ u γ K - LK D o fs sn ε μ u γ J = ∑ e ∈ K \ J, te D o fs sn ε e - (DK D o fs sn γ ε K - DK D o fs sn γ ε J) := by
    unfold LK; rw [← Finset.sum_sdiff hJ]; abel
  have b1 : |(ev v (∑ e ∈ K \ J, te D o fs sn ε e)).re| ≤ (K \ J).card * (wc' D / D.aStar * (cM D + 4 * cR D / cM D)) := by
    rw [ev_sum', Complex.re_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
    refine (te_rle hD ho hG e0 e hv hf).trans (le_of_eq ?_)
    have : 4 * (cR D * ε^2) / (cM D * ε^2) = 4 * cR D / cM D := by rw [← mul_assoc]; exact mul_div_mul_right _ _ (by positivity)
    rw [this]
  have b2 := (re_ev_le v (DK D o fs sn γ ε K - DK D o fs sn γ ε J)).trans (mul_le_mul_of_nonneg_right (DK_diff hD ho hG hR.s hR.g0 hR.g1 hJ) (sq_nonneg _))
  rw [hv, one_pow, mul_one] at b2
  have d2 := congrArg (fun T => (ev v T).re) d; dsimp only at d2
  rw [ev_sub', ev_sub', Complex.sub_re, Complex.sub_re] at d2
  obtain ⟨l1, l2⟩ := abs_le.mp b1; obtain ⟨m1, m2⟩ := abs_le.mp b2
  have ce : cE D * (K \ J).card = (K \ J).card * (wc' D / D.aStar * (cM D + 4 * cR D / cM D)) + cc4D D * (K \ J).card := by unfold cE; ring
  rw [ce, ← evL]
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
include hD ho hG in
/-- **removing edges changes the ground energy by a constant for each edge** -/
theorem edge_cmp (hR : Rng D ε μ u γ) {J K : Finset I} (hJ : J ⊆ K) :
    |gE D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ - gE D o (fun e : J => fs e.1) (fun e : J => sn e.1) ε μ u γ| ≤ cE D * (K \ J).card := by
  rw [(LK_h (o := o) (fs := fs) (sn := sn) hD hR.e0.ne' μ u γ K).2, (LK_h (o := o) (fs := fs) (sn := sn) hD hR.e0.ne' μ u γ J).2]
  have a := edge_one hD ho hG hR hJ (Or.inl ⟨rfl, rfl⟩); have b := edge_one hD ho hG hR hJ (Or.inr ⟨rfl, rfl⟩)
  rw [abs_le]; constructor <;> linarith
end L
end FH.HX.Pm
#print axioms FH.HX.Pm.edge_cmp
