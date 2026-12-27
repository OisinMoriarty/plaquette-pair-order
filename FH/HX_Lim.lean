/-
FH.HX_Lim: (Y3) and (Y5) of Lemma I.15 in the limit along an ultrafilter: `Y3a`, `Y3b`, `Y5`.
-/
import FH.HX_Pos
import FH.HX_GNS

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## balls -/
section Ball
variable {L : ℕ} [NeZero L]
def Bl (c : Site L) : ℕ → Finset (Site L)
  | 0 => {c}
  | R+1 => nb (Bl c R)
lemma Bl_card (c : Site L) (R : ℕ) : (Bl c R).card ≤ 9^R := by
  induction R with
  | zero => simp [Bl]
  | succ R ih => exact (nb_card _).trans (by rw [pow_succ]; omega)
lemma Bl_ne (c : Site L) (R : ℕ) : (Bl c R).Nonempty := by
  induction R with
  | zero => simp [Bl]
  | succ R ih => exact ih.mono (nb_sub _)
lemma Bl_mono (c : Site L) {R R' : ℕ} (h : R ≤ R') : Bl c R ⊆ Bl c R' := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (nb_sub _)
lemma exc_nn {σ : SOp L} (h : IsState σ) : 0 ≤ exc σ := div_nonneg (sub_nonneg.mpr (ex_ge_gs h _)) (Nn_pos (L := L)).le
lemma DD_bd {c : Site L} {R : ℕ} {A : SOp L} (h : Lo (Bl c R) A) {M : ℝ} (hM : opN A ≤ M) : opN (DD A) ≤ 8 * 9^R * M := by
  refine (DD_le h).trans ?_
  have : ((Bl c R).card:ℝ) ≤ 9^R := by exact_mod_cast Bl_card c R
  exact mul_le_mul (by linarith) hM (opN_nonneg _) (by positivity)
/-- the form of (Y3) before it is simplified -/
def qf (σ A : SOp L) : ℝ := (ex σ (Aᴴ * DD A)).re - 1/2 * (ex σ (DD (Aᴴ * A))).re
lemma qf_smul (σ A : SOp L) (c : ℝ) : qf σ ((c:ℂ) • A) = c^2 * qf σ A := by
  unfold qf; rw [DD_smul, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, DD_smul, DD_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [ex_smul', Complex.re_ofReal_mul]; ring
lemma qf_add {σ : SOp L} (h : IsState σ) (A : SOp L) (c : ℂ) : qf σ (A + c • 1) = qf σ A + (conj c * ex σ (DD A)).re := by
  unfold qf
  have e1 : (A + c • 1)ᴴ = Aᴴ + conj c • 1 := by rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]; rfl
  have e2 : DD (A + c • 1) = DD A := by rw [DD_add, DD_smul, DD_one, smul_zero, add_zero]
  have e3 : (Aᴴ + conj c • 1) * (A + c • 1) = Aᴴ * A + c • Aᴴ + conj c • A + (conj c * c) • 1 := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; rw [smul_add, smul_smul, mul_comm c]; abel
  rw [e2, e1, e3, DD_add, DD_add, DD_add, DD_smul, DD_smul, DD_smul, DD_one, smul_zero, add_zero, add_mul, smul_mul_assoc, one_mul, DD_star]
  simp only [ex_add', ex_smul']
  have : ex σ (-(DD A)ᴴ) = -conj (ex σ (DD A)) := by rw [← ex_star' h.herm]; unfold ex; rw [mul_neg, trace_neg]
  rw [this]; simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring
end Ball

variable {Lk : ℕ → ℕ} [nz : ∀ k, NeZero (Lk k)] {σ : ∀ k, SOp (Lk k)} {y : ∀ k, Site (Lk k)} {U : Ultrafilter ℕ}
abbrev Fam (Lk : ℕ → ℕ) [∀ k, NeZero (Lk k)] := ∀ k, SOp (Lk k)
/-- supported near `y_k`, uniformly -/
def LF (y : ∀ k, Site (Lk k)) (R : ℕ) (X : Fam Lk) : Prop := ∀ k, Lo (Bl (y k) R) (X k)
/-- standing hypotheses -/
structure Hyp (σ : ∀ k, SOp (Lk k)) (U : Ultrafilter ℕ) : Prop where
  st : ∀ k, IsState (σ k)
  tr : ∀ k, TransInv (σ k)
  ev : ∀ k, Even (Lk k)
  big : ∀ᶠ k in U, 4 ≤ Lk k
  ex0 : Tendsto (fun k => exc (σ k)) U (𝓝 0)
variable (h : Hyp σ U)
lemma ex_bd (h : Hyp σ U) {Z : Fam Lk} {M : ℝ} (hM : ∀ k, opN (Z k) ≤ M) : Tendsto (fun k => ex (σ k) (Z k)) U (𝓝 (lm U fun k => ex (σ k) (Z k))) :=
  lm_t U fun k => (ex_norm_le (h.st k) _).trans (hM k)
lemma small_r {q C : ℝ} (hC : 0 ≤ C) (h : ∀ r, 0 < r → r ≤ 1/2 → 0 ≤ r^2 * q + C * r^3) : 0 ≤ q := by
  by_contra hq; push_neg at hq
  have r0 : 0 < min (1/2) (-q / (2 * (C + 1))) := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have k := h _ r0 (min_le_left _ _)
  set r := min (1/2) (-q / (2 * (C + 1)))
  have r2 : r * (2 * (C + 1)) ≤ -q := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have : 0 ≤ r^2 * (q + C * r) := by calc 0 ≤ _ := k
                                    _ = _ := by ring
  have := nonneg_of_mul_nonneg_right this (pow_pos r0 2); nlinarith
include h
lemma qf_lim {R : ℕ} {X : Fam Lk} (l : LF y R X) {M : ℝ} (hM : ∀ k, opN (X k) ≤ M) {q : ℝ} (hq : Tendsto (fun k => qf (σ k) (X k)) U (𝓝 q)) : 0 ≤ q := by
  have M0 : 0 ≤ M := (opN_nonneg _).trans (hM 0)
  set c : ℝ := (M + 1)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have n1 : ∀ k, opN ((c:ℂ) • X k) ≤ 1 := fun k => (opN_smul' _ _).trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg c0.le, hc, inv_mul_le_iff₀ (by positivity)]; have := hM k; linarith)
  have key : 0 ≤ c^2 * q := by
    refine small_r (C := 144 * 9^R) (by positivity) fun r r0 r1 => ?_
    have t : Tendsto (fun k => exc (σ k) * (9^(R+1))^2 + r^2 * (c^2 * qf (σ k) (X k)) + 144 * 9^R * r^3) U (𝓝 (0 * (9^(R+1))^2 + r^2 * (c^2 * q) + 144 * 9^R * r^3)) :=
      ((h.ex0.mul_const _).add ((hq.const_mul _).const_mul _)).add tendsto_const_nhds
    rw [zero_mul, zero_add] at t
    refine ge_of_tendsto t (Eventually.of_forall fun k => ?_)
    have p := pos_pre (h.st k) (h.tr k) ((l k).smul (c:ℂ)) (Bl_ne _ _) (n1 k) r0 r1
    have e : (ex (σ k) (((c:ℂ) • X k)ᴴ * DD ((c:ℂ) • X k))).re - 1/2 * (ex (σ k) (DD (((c:ℂ) • X k)ᴴ * ((c:ℂ) • X k)))).re = c^2 * qf (σ k) (X k) := qf_smul _ _ _
    rw [e] at p
    have a : ((nb (Bl (y k) R)).card:ℝ) ≤ 9^(R+1) := by exact_mod_cast Bl_card (y k) (R+1)
    have b : ((Bl (y k) R).card:ℝ) ≤ 9^R := by exact_mod_cast Bl_card (y k) R
    have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (exc_nn (h.st k))
    have b2 := mul_le_mul_of_nonneg_right b (pow_nonneg r0.le 3)
    linarith
  exact nonneg_of_mul_nonneg_right key (by positivity)
lemma mulB {X Y : Fam Lk} {M M' : ℝ} (hM : ∀ k, opN (X k) ≤ M) (hM' : ∀ k, opN (Y k) ≤ M') (k : ℕ) : opN ((X k)ᴴ * Y k) ≤ M * M' :=
  (opN_mul _ _).trans (mul_le_mul ((opN_star_le _).trans (hM k)) (hM' k) (opN_nonneg _) ((opN_nonneg _).trans (hM k)))
/-- `ω(DX) = 0` -/
theorem Y3a {R : ℕ} {X : Fam Lk} (l : LF y R X) {M : ℝ} (hM : ∀ k, opN (X k) ≤ M) : Tendsto (fun k => ex (σ k) (DD (X k))) U (𝓝 0) := by
  have t1 := ex_bd h (Z := fun k => DD (X k)) fun k => DD_bd (l k) (hM k)
  have t2 := ex_bd h (Z := fun k => (X k)ᴴ * DD (X k)) (mulB h hM fun k => DD_bd (l k) (hM k))
  have t3 := ex_bd h (Z := fun k => DD ((X k)ᴴ * X k)) fun k => DD_bd ((l k).star.mul (l k)) (mulB h hM hM k)
  set E := lm U fun k => ex (σ k) (DD (X k))
  set q := (lm U fun k => ex (σ k) ((X k)ᴴ * DD (X k))).re - 1/2 * (lm U fun k => ex (σ k) (DD ((X k)ᴴ * X k))).re
  have re {f : ℕ → ℂ} {z : ℂ} (hf : Tendsto f U (𝓝 z)) : Tendsto (fun k => (f k).re) U (𝓝 z.re) := (Complex.continuous_re.tendsto _).comp hf
  have tq : Tendsto (fun k => qf (σ k) (X k)) U (𝓝 q) := (re t2).sub ((re t3).const_mul _)
  have key : ∀ c : ℂ, 0 ≤ q + (conj c * E).re := fun c => by
    refine qf_lim h (R := R) (X := fun k => X k + c • 1) (M := M + ‖c‖) (fun k => (l k).add (Lo.one.smul c)) (fun k => (opN_add _ _).trans (add_le_add (hM k) ((opN_smul' _ _).trans ?_))) ?_
    · have := mul_le_mul_of_nonneg_left (opN_one (n := Spin (Lk k))) (norm_nonneg c); linarith
    · simp only [qf_add (h.st _)]; exact tq.add (re (t1.const_mul _))
  have hE : E = 0 := by
    by_contra hE
    have n0 : 0 < Complex.normSq E := Complex.normSq_pos.mpr hE
    have := key (((-(|q| + 1) / Complex.normSq E : ℝ) : ℂ) * E)
    rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj E), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, div_mul_cancel₀ _ n0.ne'] at this
    have := le_abs_self q; linarith
  rw [hE] at t1; exact t1
/-- `ω(X†DX) ≥ 0` -/
theorem Y3b {R : ℕ} {X : Fam Lk} (l : LF y R X) {M : ℝ} (hM : ∀ k, opN (X k) ≤ M) {q : ℝ} (hq : Tendsto (fun k => (ex (σ k) ((X k)ᴴ * DD (X k))).re) U (𝓝 q)) : 0 ≤ q := by
  have t3 := (Complex.continuous_re.tendsto _).comp (Y3a h (X := fun k => (X k)ᴴ * X k) (fun k => (l k).star.mul (l k)) (mulB h hM hM))
  have := hq.sub (t3.const_mul (1/2)); simp only [Complex.zero_re, mul_zero, sub_zero] at this
  exact qf_lim h l hM this
/-- (Y5) -/
theorem Y5 {R : ℕ} {O : Fam Lk} (l : LF y R O) (hO : ∀ k, Herm (O k)) {M : ℝ} (hM : ∀ k, opN (O k) ≤ M) (e : ∀ k, Link (Lk k)) (far : ∀ᶠ k in U, Disjoint (e k).set (Bl (y k) R))
    (G : ∀ k, Site (Lk k) → SOp (Lk k)) (hG : (∀ k, G k = s1 (Lk k)) ∨ ∀ k, G k = s2 (Lk k)) {q w : ℝ} (hq : Tendsto (fun k => (ex (σ k) ((O k)ᴴ * DD (O k))).re) U (𝓝 q))
    (hw : Tendsto (fun k => (ex (σ k) ((G k (e k).fst - G k (e k).snd) * O k)).re) U (𝓝 w)) : w^2 ≤ 1/2 * q := by
  have M0 : 0 ≤ M := (opN_nonneg _).trans (hM 0)
  set c : ℝ := (M + 1)⁻¹ with hc
  have c0 : 0 < c := by positivity
  have n1 : ∀ k, opN ((c:ℂ) • O k) ≤ 1 := fun k => (opN_smul' _ _).trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg c0.le, hc, inv_mul_le_iff₀ (by positivity)]; have := hM k; linarith)
  have t3 := (Complex.continuous_re.tendsto _).comp (Y3a h (X := fun k => O k * O k) (fun k => (l k).mul (l k)) (M := M * M) fun k => (opN_mul _ _).trans (mul_le_mul (hM k) (hM k) (opN_nonneg _) M0))
  have key : 0 ≤ c^2 * (1/4 * q) - (c*w)^2/2 := by
    refine small_r (C := 144 * 9^R) (by positivity) fun r r0 r1 => ?_
    have t : Tendsto (fun k => exc (σ k) * (9^(R+1) + 2)^2 + (r * (c * w))^2/2 - (r * (c * w)) * r * (c * (ex (σ k) ((G k (e k).fst - G k (e k).snd) * O k)).re)
        + r^2 * (1/4 * (c^2 * (ex (σ k) ((O k)ᴴ * DD (O k))).re) - 1/8 * (c^2 * (ex (σ k) (DD (O k * O k))).re)) + 144 * 9^R * r^3) U
        (𝓝 (0 * (9^(R+1) + 2)^2 + (r * (c * w))^2/2 - (r * (c * w)) * r * (c * w) + r^2 * (1/4 * (c^2 * q) - 1/8 * (c^2 * (0:ℂ).re)) + 144 * 9^R * r^3)) :=
      ((((h.ex0.mul_const _).add tendsto_const_nhds).sub ((hw.const_mul _).const_mul _)).add ((((hq.const_mul _).const_mul _).sub ((t3.const_mul _).const_mul _)).const_mul _)).add tendsto_const_nhds
    have e0 : (0 * (9^(R+1) + 2)^2 + (r * (c * w))^2/2 - (r * (c * w)) * r * (c * w) + r^2 * (1/4 * (c^2 * q) - 1/8 * (c^2 * (0:ℂ).re)) + 144 * 9^R * r^3 : ℝ) = r^2 * (c^2 * (1/4 * q) - (c*w)^2/2) + 144 * 9^R * r^3 := by
      rw [Complex.zero_re]; ring
    rw [e0] at t
    refine ge_of_tendsto t ?_
    filter_upwards [far, h.big] with k hk h4
    have p := Y5_pre (h.ev k) h4 (h.st k) (h.tr k) ((hO k).rsmul c) ((l k).smul (c:ℂ)) (n1 k) (e k) hk r0 r1 (lam := r * (c * w)) (G k) (by rcases hG with g | g; exacts [Or.inl (g k), Or.inr (g k)])
    have x1 : (ex (σ k) ((G k (e k).fst - G k (e k).snd) * ((c:ℂ) • O k))).re = c * (ex (σ k) ((G k (e k).fst - G k (e k).snd) * O k)).re := by rw [mul_smul_comm, ex_smul', Complex.re_ofReal_mul]
    have x2 : (ex (σ k) (((c:ℂ) • O k)ᴴ * DD ((c:ℂ) • O k))).re = c^2 * (ex (σ k) ((O k)ᴴ * DD (O k))).re := by
      rw [DD_smul, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, ex_smul', ex_smul', Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
    have x3 : (ex (σ k) (DD (((c:ℂ) • O k) * ((c:ℂ) • O k)))).re = c^2 * (ex (σ k) (DD (O k * O k))).re := by
      rw [smul_mul_assoc, mul_smul_comm, DD_smul, DD_smul, ex_smul', ex_smul', Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
    rw [x1, x2, x3] at p
    have a : ((nb (Bl (y k) R) ∪ (e k).set).card:ℝ) ≤ 9^(R+1) + 2 := by
      have := Finset.card_union_le (nb (Bl (y k) R)) (e k).set; have a := Bl_card (y k) (R+1); have b := set_card (e k)
      have : (nb (Bl (y k) R) ∪ (e k).set).card ≤ 9^(R+1) + 2 := this.trans (add_le_add a b)
      exact_mod_cast this
    have b : ((Bl (y k) R).card:ℝ) ≤ 9^R := by exact_mod_cast Bl_card (y k) R
    have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (exc_nn (h.st k))
    have b2 := mul_le_mul_of_nonneg_right b (pow_nonneg r0.le 3)
    linarith
  have : 0 ≤ c^2 * (1/4 * q - w^2/2) := by calc 0 ≤ _ := key
                                        _ = _ := by ring
  have := nonneg_of_mul_nonneg_right this (by positivity); linarith
#print axioms Y5
end FH.HX
