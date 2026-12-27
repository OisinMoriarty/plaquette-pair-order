/-
FH.HX_TZM: failures are rare in a minimiser, for every graph of degree at most 4 (`fail_le`), and one edge changes the ground energy by a constant
(`edge_cmp`). The argument is made before the rotation: the link terms `W_e/(a_* ε)` have no diagonal part on success. Used for Lemma G.1.
-/
import FH.HX_TZL
import FH.HX_Par

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
lemma iso_act {V : Matrix n n ℂ} (hV : Vᴴ * V = 1) (v : Vec n) : ‖act V v‖ = ‖v‖ := by
  have : (Inner.inner ℂ (act V v) (act V v) : ℂ) = Inner.inner ℂ v v := by rw [inner_act_left, ← act_mul, hV, act_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have : ‖act V v‖^2 = ‖v‖^2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
lemma gs_cj {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (A : Matrix n n ℂ) : gs (cj U A) = gs A := by
  have ev' : ∀ v, ev v (cj U A) = ev (act Uᴴ v) A := fun v => by unfold ev cj; rw [act_mul, act_mul, inner_act_left Uᴴ, conjTranspose_conjTranspose]
  unfold gs; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨act Uᴴ v, by rw [iso_act (by rw [conjTranspose_conjTranspose]; exact h1), hv], by rw [ev']⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨act U v, by rw [iso_act h2, hv], by rw [ev', ← act_mul, h2, act_one]⟩
/-- a lowest eigenvector -/
lemma low_vec [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) : ∃ v : Vec n, ‖v‖ = 1 ∧ act H v = (gs H : ℂ) • v := by
  have hc : Continuous fun v : Vec n => (ev v H).re := by
    unfold ev act; exact Complex.continuous_re.comp (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _))
  have ne : (Metric.sphere (0 : Vec n) 1).Nonempty := ⟨eV H hH (Classical.arbitrary n), by rw [mem_sphere_zero_iff_norm]; exact eV_norm H hH _⟩
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMinOn ne hc.continuousOn
  rw [mem_sphere_zero_iff_norm] at hv
  exact ⟨v, hv, eig_of hH hv (gs_ge_of hH fun w hw => hm (mem_sphere_zero_iff_norm.mpr hw))⟩
lemma opN_diag {d : n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |d i| ≤ c) : opN (diagonal fun i => (d i : ℂ)) ≤ c := by
  refine opN_le hc fun v => ?_
  have h2 : ‖act (diagonal fun i => (d i : ℂ)) v‖^2 ≤ (c * ‖v‖)^2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have e : act (diagonal fun i => (d i : ℂ)) v s = (d s : ℂ) * v s := by
      rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h _) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
lemma ev_sub' (v : Vec n) (A B : Matrix n n ℂ) : ev v (A - B) = ev v A - ev v B := by unfold ev; rw [act_sub, inner_sub_right]
lemma re_ev_le (v : Vec n) (A : Matrix n n ℂ) : |(ev v A).re| ≤ opN A * ‖v‖^2 := (Complex.abs_re_le_norm _).trans (ev_opN v A)
end gen

section L
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn)
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
/-- one-site part and link term before the rotation -/
def osl (D : Local) (ε μ u : ℝ) : Matrix Loc Loc ℂ := (((D.aStar * ε^2)⁻¹ : ℝ):ℂ) • hl D + fl μ u
def te (D : Local) (o : S → ℕ) (fs sn : I → S) (ε : ℝ) (e : I) : MM := (((D.aStar * ε)⁻¹ : ℝ):ℂ) • gW D o fs sn z0 e
def LK (D : Local) (o : S → ℕ) (fs sn : I → S) (ε μ u γ : ℝ) (K : Finset I) : MM := ∑ x : S, HI.emb x (osl D ε μ u) + ∑ e ∈ K, te D o fs sn ε e - DK D o fs sn γ ε K
lemma Et_cons {A : MM} (h : Cons A) (t : ℝ) : Cons (Et A t) := by
  unfold Et HI.uexp; exact ((h.smul _).smul _).fcal _
include hD in
lemma S1K_cons (K : Finset I) : Cons (S1K D o fs sn K) := Cons.sum _ fun e => SX_cons hD _ _ (by rw [gW0]; exact Wop_cons _ _ _ _)
include hD in
lemma S2K_cons (K : Finset I) : Cons (S2K D o fs sn K) := by
  have c1 : ∀ e, Cons (gS1e D o fs sn z0 e) := fun e => SX_cons hD _ _ (by rw [gW0]; exact Wop_cons _ _ _ _)
  have cB : ∀ e, Cons (gB D o fs sn z0 e) := fun e => by
    have w : Cons (gW D o fs sn z0 e) := by rw [gW0]; exact Wop_cons _ _ _ _
    exact w.sub ((offX_cons hD _ w).smul _)
  have c2 : ∀ p : I × I, Cons (s2G D o fs sn p.1 p.2) := fun p => by
    unfold s2G; split_ifs
    · exact SX_cons hD _ _ (((c1 _).mul (cB _)).sub ((cB _).mul (c1 _)))
    · exact Cons.zero
  exact Cons.sum _ c2
lemma fl_dg (μ u : ℝ) : (∑ x : S, HI.emb x (fl μ u) : MM) = diagonal fun s => (((-μ * (((HI.cnt nup s : ℝ) + HI.cnt ndn s) / 2 - Fintype.card S) - u * ((HI.cnt nup s : ℝ) - HI.cnt ndn s) : ℝ)) : ℂ) := by
  ext s t; rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst h; rw [diagonal_apply_eq]
    have : ∀ x : S, (HI.emb x (fl μ u) : MM) s s = (((-μ * (((nup (s x) : ℝ) + ndn (s x)) / 2 - 1) - u * ((nup (s x) : ℝ) - ndn (s x))) : ℝ) : ℂ) := fun x => by
      rw [emb_entry, if_pos fun _ _ => rfl]; unfold fl; rw [diagonal_apply_eq]
    simp only [this]; rw [← Complex.ofReal_sum]; congr 1
    unfold HI.cnt; push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [diagonal_apply_ne _ h]; refine Finset.sum_eq_zero fun x _ => ?_
    rw [emb_entry]; split_ifs with h1
    · unfold fl; rw [diagonal_apply_ne]; intro h2; apply h; funext y
      by_cases hy : y = x
      · rw [hy, h2]
      · exact h1 y hy
    · rfl
include hD in
set_option maxHeartbeats 1600000 in
/-- **the generator before the rotation** -/
theorem LK_eq {ε : ℝ} (e0 : ε ≠ 0) (μ u γ : ℝ) (K : Finset I) : ∃ U : MM, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    gK D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ = cj U (LK D o fs sn ε μ u γ K) := by
  have s1 : gS1 D o (fun e : K => fs e.1) (fun e : K => sn e.1) z0 = S1K D o fs sn K := Finset.sum_coe_sort K fun e => gS1e D o fs sn z0 e
  have s2 : gS2 D o (fun e : K => fs e.1) (fun e : K => sn e.1) z0 = S2K D o fs sn K := by
    rw [gS2_s2]; unfold S2K; rw [Finset.sum_product]
    rw [← Finset.sum_coe_sort K]; exact Finset.sum_congr rfl fun e _ => Finset.sum_coe_sort K fun e' => s2G D o fs sn e.1 e'
  set A1 := Et (S1K D o fs sn K) ε with hA1
  set A2 := Et (S2K D o fs sn K) (ε^2) with hA2
  have u1 := Et_unit (skK1 (D := D) (o := o) (fs := fs) (sn := sn) K) ε
  have u2 := Et_unit (skK2 (D := D) (o := o) (fs := fs) (sn := sn) K) (ε^2)
  have hU : gU D o (fun e : K => fs e.1) (fun e : K => sn e.1) z0 ε = A2 * A1 := by
    unfold gU; rw [s1, s2, hA1, hA2]; unfold Et; rw [E_uexp ((skK1 K).rsmul ε), E_uexp ((skK2 K).rsmul (ε^2))]
  have hV : gV D o (fun e : K => fs e.1) (fun e : K => sn e.1) z0 ε = (A2 * A1)ᴴ := by
    rw [← hU, gU_star]; congr 1; funext e; simp
  have hUU : (A2 * A1) * (A2 * A1)ᴴ = 1 := by
    rw [conjTranspose_mul]; calc _ = A2 * (A1 * A1ᴴ) * A2ᴴ := by simp only [mul_assoc]
      _ = 1 := by rw [u1.1, mul_one, u2.1]
  have hUU' := mul_eq_one_comm.mp hUU
  refine ⟨A2 * A1, hUU, hUU', ?_⟩
  set U := A2 * A1 with hUd
  have dk : cj U (DK D o fs sn γ ε K) = PK D fs sn γ K := by
    unfold DK FK; rw [Et_neg (skK1 K), Et_neg (skK2 K), ← hA1, ← hA2, hUd]; unfold cj
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    calc _ = A2 * (A1 * A1ᴴ) * (A2ᴴ * PK D fs sn γ K * A2) * (A1 * A1ᴴ) * A2ᴴ := by simp only [mul_assoc]
      _ = (A2 * A2ᴴ) * PK D fs sn γ K * (A2 * A2ᴴ) := by rw [u1.1]; simp only [mul_assoc, mul_one, one_mul]
      _ = _ := by rw [u2.1, one_mul, mul_one]
  have cU : Cons U := by rw [hUd]; exact (Et_cons (S2K_cons hD K) _).mul (Et_cons (S1K_cons hD K) _)
  have fe := fl_dg (S := S) μ u
  have cf : cj U (∑ x : S, HI.emb x (fl μ u)) = ∑ x : S, HI.emb x (fl μ u) := by
    have := cU.h fun p => (((-μ * (((p.1 : ℝ) + p.2) / 2 - Fintype.card S) - u * ((p.1 : ℝ) - p.2) : ℝ)) : ℂ)
    unfold CD at this; rw [fe]; unfold cj; exact (congrArg (· * Uᴴ) this).trans ((mul_assoc _ _ _).trans ((congrArg _ hUU).trans (mul_one _)))
  have hel : gHel D o (fun e : K => fs e.1) (fun e : K => sn e.1) z0 ε = ∑ x, D.hx o x + (ε:ℂ) • ∑ e ∈ K, gW D o fs sn z0 e := by
    unfold gHel; congr 2; exact Finset.sum_coe_sort K fun e => gW D o fs sn z0 e
  have hph : (gPhi D (fun e : K => fs e.1) (fun e : K => sn e.1) : MM) = ∑ e ∈ K, phg D fs sn e := Finset.sum_coe_sort K fun e => phg D fs sn e
  have a0 := aStar_pos hD
  have Lsplit : LK D o fs sn ε μ u γ K = (((D.aStar * ε^2)⁻¹ : ℝ):ℂ) • (∑ x, D.hx o x + (ε:ℂ) • ∑ e ∈ K, gW D o fs sn z0 e) + ∑ x : S, HI.emb x (fl μ u) - DK D o fs sn γ ε K := by
    unfold LK osl te; simp only [emb_add, emb_smul, ← hx_emb (o := o)]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add, smul_smul]
    have : (((D.aStar * ε^2)⁻¹ : ℝ):ℂ) * (ε:ℂ) = (((D.aStar * ε)⁻¹ : ℝ):ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp
    rw [this]; abel
  rw [Lsplit, cj_sub, cj_add, cj_smul, dk, cf]
  unfold gK gH; rw [hU, hV, hel, hph]; unfold PK cj
  have k : (((D.aStar * ε^2)⁻¹ : ℝ):ℂ) * ((ε^2:ℝ):ℂ) = ((D.aStar⁻¹ : ℝ):ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp
  rw [smul_sub, smul_smul, k]; abel
/-! ### the channel at a site -/
/-- `|2⟩⟨α|` -/
def ket2 (D : Local) (α : Loc) : Matrix Loc Loc ℂ := fun s t => if t = α then (D.v2 s : ℂ) else 0
def m2 (D : Local) (O : Matrix Loc Loc ℂ) : ℂ := ∑ s, ∑ t, (D.v2 s : ℂ) * O s t * D.v2 t
include hD in
lemma ket2_Po (α : Loc) : Po o (par (nocc α)) (ket2 D α) := by
  obtain ⟨A, hA⟩ := Po_even (o := o) (O := ket2 D (indi ∅)) (fun s t h => by
    unfold ket2 at h
    by_cases k : t = indi ∅
    · rw [if_pos k] at h; have h2 : D.v2 s ≠ 0 := fun e => h (by rw [e]; simp)
      rw [nocc2 hD h2, k]; simp [nocc, indi]
    · rw [if_neg k] at h; exact absurd rfl h)
  obtain ⟨B, hB⟩ := Po_ket (o := o) (Finset.univ.filter fun m => α m = true)
  rw [indi_supp] at hB
  refine Po.of ⟨_, hA.mul hB.star⟩ (by rw [Bool.false_xor]; rfl) ?_
  rw [conjTranspose_single, star_one]; ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (indi ∅)]
  · rw [single_app]; unfold ket2; rw [if_pos rfl]; by_cases k : t = α
    · subst k; simp
    · rw [if_neg k, if_neg fun h => k h.2.symm, mul_zero]
  · intro b _ hb; unfold ket2; rw [if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
include hD in
lemma krs (o : S → ℕ) (x : S) : ∃ (k : Loc → MM) (p : Loc → Bool), (∀ α, Al o {x} (p α) (k α)) ∧ ∀ O, ∑ α, (k α)ᴴ * HI.emb x O * k α = m2 D O • 1 := by
  choose B hB using fun α => ket2_Po hD (o := o) α
  refine ⟨fun α => B α x, fun α => par (nocc α), fun α => R_Al (hB α) (Finset.mem_singleton_self x), fun O => ?_⟩
  have e : ∀ α, (B α x)ᴴ * HI.emb x O * B α x = HI.emb x ((ket2 D α)ᴴ * O * ket2 D α) := fun α => by
    rw [(hB α).val x, conjTranspose_mul, JP_star, emb_star]
    calc _ = HI.emb x (ket2 D α)ᴴ * (JP o (par (nocc α)) x * HI.emb x O) * JP o (par (nocc α)) x * HI.emb x (ket2 D α) := by simp only [mul_assoc]
      _ = HI.emb x (ket2 D α)ᴴ * HI.emb x O * (JP o (par (nocc α)) x * JP o (par (nocc α)) x) * HI.emb x (ket2 D α) := by rw [JP_comm]; simp only [mul_assoc]
      _ = _ := by rw [JP_mul, Bool.xor_self]; simp only [JP, Bool.false_eq_true, if_false, mul_one]; rw [emb_mul, emb_mul]
  simp only [e]
  have : ∀ F : Loc → Matrix Loc Loc ℂ, (∑ α, HI.emb x (F α) : MM) = HI.emb x (∑ α, F α) := fun F => by
    ext s t; rw [Matrix.sum_apply, emb_entry]; split_ifs with h
    · rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun α _ => by rw [emb_entry, if_pos h]
    · exact Finset.sum_eq_zero fun α _ => by rw [emb_entry, if_neg h]
  rw [this, ← emb_one x, ← emb_smul]; congr 1
  ext a b; rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have t : ∀ α, ((ket2 D α)ᴴ * O * ket2 D α) a b = if a = α ∧ b = α then m2 D O else 0 := fun α => by
    have e1 : ((ket2 D α)ᴴ * O * ket2 D α) a b = ∑ t, (∑ s, star (ket2 D α s a) * O s t) * ket2 D α t b := by rw [Matrix.mul_apply]; rfl
    rw [e1]; by_cases h1 : a = α
    · by_cases h2 : b = α
      · rw [if_pos ⟨h1, h2⟩]; unfold m2 ket2; simp only [if_pos h1, if_pos h2]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by rw [Complex.star_def, Complex.conj_ofReal]
      · rw [if_neg fun h => h2 h.2]; unfold ket2; simp only [if_neg h2, mul_zero, Finset.sum_const_zero]
    · rw [if_neg fun h => h1 h.1]; unfold ket2; simp only [if_neg h1, star_zero, zero_mul, Finset.sum_const_zero]
  simp only [t]
  by_cases h : a = b
  · subst h; rw [one_apply_eq, mul_one]; simp
  · rw [one_apply_ne h, mul_zero]; refine Finset.sum_eq_zero fun α _ => if_neg ?_; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
include hD in
lemma m2_osl (ε μ u : ℝ) : m2 D (osl D ε μ u) = 0 := by
  have a : ∀ O, m2 D O = Inner.inner ℂ (lv D.v2) (act O (lv D.v2)) := fun O => by
    unfold m2; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, act_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    show _ = O s t * (D.v2 t : ℂ) * conj (D.v2 s : ℂ); rw [Complex.conj_ofReal]; ring
  have h1 : act (hl D) (lv D.v2) = 0 := hl_v hD false
  have h2 : act (fl μ u) (lv D.v2) = 0 := by
    ext s; unfold fl; rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    show _ * (D.v2 s : ℂ) = 0
    by_cases h : D.v2 s = 0
    · rw [h]; simp
    · obtain ⟨e1, e2⟩ := hD.two s h; rw [e1, e2]; push_cast; ring
  rw [a]; unfold osl; rw [act_add, act_smul, h1, h2, smul_zero, add_zero, inner_zero_right]
include hD in
lemma m2_1 : m2 D 1 = 1 := by
  obtain ⟨h⟩ : Nonempty Unit := ⟨()⟩
  have n : ∑ s, D.v2 s * D.v2 s = 1 := by
    have := hD.unit2; have h2 : ‖lift1 D.v2‖^2 = 1 := by rw [this, one_pow]
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eU1.symm] at h2; rw [← h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = ‖((D.v2 s : ℝ):ℂ)‖^2; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
  unfold m2; rw [show (1:ℂ) = ((∑ s, D.v2 s * D.v2 s : ℝ):ℂ) by rw [n]; simp]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [one_apply_ne (Ne.symm hb)]; ring) (by simp), one_apply_eq, mul_one]
include hD in
lemma m2_q : m2 D (qloc D) = 0 := by
  have h1 := m2_1 hD
  have h2 : m2 D (kb D.v2 D.v2 + kb D.v4 D.v4) = 1 := by
    have e : ∀ s t, (D.v2 s : ℂ) * (kb D.v2 D.v2 + kb D.v4 D.v4) s t * D.v2 t = (D.v2 s * D.v2 s : ℂ) * (D.v2 t * D.v2 t) + (D.v2 s * D.v4 s : ℂ) * (D.v2 t * D.v4 t) := fun s t => by rw [Matrix.add_apply]; unfold kb; ring
    have o' : ∑ s, (D.v2 s * D.v4 s : ℂ) = 0 := by have := hD.orth; exact_mod_cast congrArg Complex.ofReal this
    have n : ∑ s, (D.v2 s * D.v2 s : ℂ) = 1 := by
      rw [← h1]; unfold m2; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s (fun b _ hb => by rw [one_apply_ne (Ne.symm hb)]; ring) (by simp), one_apply_eq, mul_one]
    unfold m2; simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, n, o']; ring
  have : m2 D (qloc D) = m2 D 1 - m2 D (kb D.v2 D.v2 + kb D.v4 D.v4) := by
    unfold m2 qloc; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by rw [Matrix.sub_apply]; ring
  rw [this, h1, h2, sub_self]
/-! ### link terms -/
/-- failure weight -/
def Nf (D : Local) (x : S) (w : Vec (S → Loc)) : ℝ := ‖act (D.qF x) w‖^2
include hD ho hG in
/-- a link term has no diagonal part on success -/
lemma te_le {ε M : ℝ} (e0 : 0 < ε) (hM : 0 < M) (e : I) (w : Vec (S → Loc)) :
    |(ev w (te D o fs sn ε e)).re| ≤ wc' D / D.aStar * (M * ‖w‖^2 + 2 * (Nf D (fs e) w + Nf D (sn e) w) / (M * ε^2)) := by
  have a0 := aStar_pos hD; have w0 := wc_nn D
  set X := gs2 fs sn e with hX
  set W := gW D o fs sn z0 e with hW
  have pwp : D.PX X * W * D.PX X = 0 := by
    have g : FH.AR.Gr (Zz (fs e)) (sz (fs e) (fs e) * sz (sn e) (fs e)) W := by rw [hW, gW0]; exact W_gr _ _ _ _
    have : sz (fs e) (fs e) * sz (sn e) (fs e) = -1 := by unfold sz; rw [if_pos rfl, if_neg (hG.ne e).symm]; ring
    rw [this] at g
    have m : fs e ∈ X := by simp [hX, gs2]
    exact FH.AR.Gr.vanish g (PX_Z hD m).1 (PX_Z hD m).2
  have dec : W = D.QX X * W + D.PX X * W * D.QX X := by
    have : D.PX X * W * D.QX X = D.PX X * W := by unfold Local.QX; rw [mul_sub, mul_one, pwp, sub_zero]
    rw [this]; unfold Local.QX; rw [sub_mul, one_mul]; abel
  set z := ‖act (D.QX X) w‖ with hz
  have nW : ∀ v, ‖act W v‖ ≤ wc' D * ‖v‖ := fun v => (norm_act_le _ _).trans (mul_le_mul_of_nonneg_right (gW_le ho e) (norm_nonneg _))
  have b1 : ‖ev w W‖ ≤ 2 * (wc' D * (‖w‖ * z)) := by
    have e1 : ev w W = Inner.inner ℂ (act (D.QX X) w) (act W w) + Inner.inner ℂ (act (D.PX X) w) (act W (act (D.QX X) w)) := by
      nth_rewrite 1 [dec]; unfold ev; rw [act_add, inner_add_right, act_mul, act_mul, act_mul, inner_act_left, inner_act_left, show (D.QX X : MM)ᴴ = D.QX X from QX_herm D X, show (D.PX X : MM)ᴴ = D.PX X from PX_herm D X]
    have pw : ‖act (D.PX X) w‖ ≤ ‖w‖ := by have := (norm_act_le (D.PX X) w).trans (mul_le_mul_of_nonneg_right (PX_le1 hD X) (norm_nonneg w)); rwa [one_mul] at this
    rw [e1]; refine (norm_add_le _ _).trans ?_
    have t1 := (norm_inner_le_norm (𝕜 := ℂ) (act (D.QX X) w) (act W w)).trans (mul_le_mul_of_nonneg_left (nW w) (norm_nonneg _))
    have t2 := (norm_inner_le_norm (𝕜 := ℂ) (act (D.PX X) w) (act W (act (D.QX X) w))).trans (mul_le_mul pw (nW _) (norm_nonneg _) (norm_nonneg _))
    rw [← hz] at t1 t2; linarith
  have b2 : z^2 ≤ 2 * (Nf D (fs e) w + Nf D (sn e) w) := by
    have e2 : (D.QX X : MM) = D.qF (fs e) + D.pS (fs e) * D.qF (sn e) := by
      have p : (D.PX X : MM) = D.pS (fs e) * D.pS (sn e) := by
        have h1 : fs e ∉ ({sn e} : Finset S) := by rw [Finset.mem_singleton]; exact hG.ne e
        rw [hX]; unfold gs2; rw [PX_ins hD h1, show ({sn e} : Finset S) = insert (sn e) ∅ from rfl, PX_ins hD (Finset.notMem_empty _), PX_emp, mul_one]
      unfold Local.QX Local.qF; rw [p]; noncomm_ring
    have p1 : opN (D.pS (fs e) : MM) ≤ 1 := pr_le (pS_star _) (pS_sq hD _)
    have t : z ≤ ‖act (D.qF (fs e)) w‖ + ‖act (D.qF (sn e)) w‖ := by
      rw [hz, e2, act_add, act_mul]; refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      have := (norm_act_le (D.pS (fs e)) (act (D.qF (sn e)) w)).trans (mul_le_mul_of_nonneg_right p1 (norm_nonneg _)); rwa [one_mul] at this
    unfold Nf; nlinarith [sq_nonneg (‖act (D.qF (fs e)) w‖ - ‖act (D.qF (sn e)) w‖), norm_nonneg (act (D.QX X) w), norm_nonneg (act (D.qF (fs e)) w), norm_nonneg (act (D.qF (sn e)) w)]
  have b3 : |(ev w (te D o fs sn ε e)).re| ≤ (D.aStar * ε)⁻¹ * (2 * (wc' D * (‖w‖ * z))) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold te; rw [ev_smul', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  refine b3.trans ?_
  have am : 2 * (‖w‖ * z) / ε ≤ M * ‖w‖^2 + z^2 / (M * ε^2) := by
    have : M * ‖w‖^2 + z^2 / (M * ε^2) - 2 * (‖w‖ * z) / ε = (M * ε * ‖w‖ - z)^2 / (M * ε^2) := by field_simp; ring
    have p : 0 ≤ (M * ε * ‖w‖ - z)^2 / (M * ε^2) := by positivity
    linarith
  have am2 : z^2 / (M * ε^2) ≤ 2 * (Nf D (fs e) w + Nf D (sn e) w) / (M * ε^2) := div_le_div_of_nonneg_right b2 (by positivity)
  calc _ = wc' D / D.aStar * (2 * (‖w‖ * z) / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end L
end FH.HX.Pm
#print axioms FH.HX.Pm.LK_eq
#print axioms FH.HX.Pm.te_le
