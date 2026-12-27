/-
FH.HR_I3 (second encoding of Parts H, I): Lemma I.3 (line 1868) proved from Lemma I.1 (`I_1'`), Lemma I.2 (proved) and the first half of
Lemma I.6(a) (a minimiser of `H_X` with `N/2` occupied sites).
-/
import FH.HR_Fill
import FH.H_Slope

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

/-- first half of Lemma I.6(a) -/
def I_6a : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L →
  ∃ v : Vec (Spin L), ‖v‖ = 1 ∧ act (HX L) v = (EX L : ℂ) • v ∧ ∀ s, v s ≠ 0 → 2 * occ s = L^2
theorem I_6a_of (h : I_6) : I_6a := fun L nz he h4 => (h L nz he h4).1

section Gen
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma nn_ev {A : Matrix n n ℂ} (v : Vec n) (Q : Matrix n n ℂ) (hQ : Qᴴ = Q) (hA : A = Q * A * Q) : |(ev v A).re| ≤ opN A * ‖act Q v‖^2 :=
  (Complex.abs_re_le_norm _).trans (ev_QTQ hQ hA)
/-- `|ω(QAQ)| ≤ ‖A‖ ω(Q)` -/
lemma ex_sand {ω A Q : Matrix n n ℂ} (h : IsState ω) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hA : A = Q * A * Q) : |(ex ω A).re| ≤ opN A * (ex ω Q).re := by
  have key : ∀ v, |(ev v A).re| ≤ opN A * (ev v Q).re := fun v => by rw [← proj_sq hQ hQQ]; exact nn_ev v Q hQ hA
  have g1 := ex_nonneg h (A := (opN A : ℂ) • Q - A) fun v => by
    have : ev v ((opN A : ℂ) • Q - A) = (opN A : ℂ) * ev v Q - ev v A := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
    rw [this, Complex.sub_re, Complex.re_ofReal_mul]; linarith [(abs_le.mp (key v)).2]
  have g2 := ex_nonneg h (A := (opN A : ℂ) • Q + A) fun v => by
    rw [ev_add, ev_smul, Complex.add_re, Complex.re_ofReal_mul]; linarith [(abs_le.mp (key v)).1]
  rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul] at g1
  rw [ex_add', ex_smul', Complex.add_re, Complex.re_ofReal_mul] at g2
  rw [abs_le]; constructor <;> linarith
lemma ex_one {ω : Matrix n n ℂ} (h : IsState ω) : ex ω 1 = 1 := by unfold ex; rw [mul_one]; exact h.tr
lemma ex_vstv (χ : Vec n) (A : Matrix n n ℂ) : ex (vst χ) A = ev χ A := by
  unfold ex ev; rw [trace_mul_comm, PiLp.inner_apply, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, act_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by unfold vst; ring
/-- a ground vector exists -/
lemma gs_att [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) : ∃ v : Vec n, ‖v‖ = 1 ∧ (ev v H).re = gs H := by
  have hne : (⊤ : Submodule ℂ (Vec n)) ≠ ⊥ := by
    haveI : Nontrivial (Vec n) := inferInstance
    exact top_ne_bot
  obtain ⟨l, v, -, h1, h2, h3⟩ := low_eig (W := ⊤) hH (fun _ _ => Submodule.mem_top) hne
  have hl : (ev v H).re = l := by unfold ev; rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  refine ⟨v, h1, le_antisymm ?_ (gs_le H v h1)⟩
  rw [hl]; refine le_csInf ⟨_, v, h1, rfl⟩ ?_
  rintro _ ⟨w, w1, rfl⟩; have := h3 w Submodule.mem_top; rwa [w1, one_pow, mul_one] at this
end Gen

/-! ## spins on the successful space -/
section Lift
variable (D : Local) (hD : D.Good) {L : ℕ} [NeZero L]
/-- the spin vector `ψ` on the successful space -/
def lft (ψ : Vec (Spin L)) : Vec (Fock L) := WithLp.toLp 2 fun t => ∑ s, (∏ x, (vv D (s x) (t x) : ℂ)) * ψ s
/-- `⟨v_a|A|v_b⟩` -/
def cmp (A : Matrix Loc Loc ℂ) : Matrix Bool Bool ℂ := fun a b => ∑ t, ∑ t', (vv D a t : ℂ) * A t t' * (vv D b t' : ℂ)
lemma lft_ev (ψ : Vec (Spin L)) (A : Site L → Matrix Loc Loc ℂ) : ev (lft D ψ) (prodEmb A) = ev ψ (prodEmb fun x => cmp D (A x)) := by
  have h2 : ev ψ (prodEmb fun x => cmp D (A x)) = ∑ s, ∑ s', conj (ψ s) * ψ s' * ∑ t : Fock L, ∑ t' : Fock L, ∏ x, ((vv D (s x) (t x) : ℂ) * A x (t x) (t' x) * (vv D (s' x) (t' x) : ℂ)) := by
    unfold ev; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, act_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have : (prodEmb fun x => cmp D (A x)) s s' = ∑ t : Fock L, ∑ t' : Fock L, ∏ x, ((vv D (s x) (t x) : ℂ) * A x (t x) (t' x) * (vv D (s' x) (t' x) : ℂ)) := by
      show ∏ x, cmp D (A x) (s x) (s' x) = _
      unfold cmp; rw [prod_sum']; exact Finset.sum_congr rfl fun t _ => by rw [prod_sum']
    rw [this]; ring
  have h1 : ev (lft D ψ) (prodEmb A) = ∑ t : Fock L, ∑ t' : Fock L, ∑ s, ∑ s', conj (ψ s) * ψ s' * ∏ x, ((vv D (s x) (t x) : ℂ) * A x (t x) (t' x) * (vv D (s' x) (t' x) : ℂ)) := by
    unfold ev; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [RCLike.inner_apply, act_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ => ?_
    show (∏ x, A x (t x) (t' x)) * (∑ s', (∏ x, (vv D (s' x) (t' x) : ℂ)) * ψ s') * conj (∑ s, (∏ x, (vv D (s x) (t x) : ℂ)) * ψ s) = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, map_mul, map_prod]
    simp only [Complex.conj_ofReal]; ring
  rw [h1, h2]; simp only [Finset.mul_sum]
  calc _ = ∑ t : Fock L, ∑ s, ∑ t' : Fock L, ∑ s', _ := Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ s, ∑ t : Fock L, ∑ t' : Fock L, ∑ s', _ := Finset.sum_comm
    _ = ∑ s, ∑ t : Fock L, ∑ s', ∑ t' : Fock L, _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_comm
variable {D}
include hD
lemma ovl (a b : Bool) : ∑ t, vv D a t * vv D b t = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp only [vv, if_true, if_false, Bool.false_eq_true, reduceCtorEq]
  · exact nrm1 hD.unit2
  · exact hD.orth
  · rw [← hD.orth]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · exact nrm1 hD.unit4
lemma cmp_kb (c d : Bool) : cmp D (kb (vv D c) (vv D d)) = fun a b => if a = c ∧ b = d then 1 else 0 := by
  ext a b; unfold cmp kb
  have : ∑ t, ∑ t', (vv D a t : ℂ) * ((vv D c t : ℂ) * (vv D d t' : ℂ)) * (vv D b t' : ℂ) = ((∑ t, vv D a t * vv D c t : ℝ):ℂ) * ((∑ t, vv D b t * vv D d t : ℝ):ℂ) := by
    push_cast; rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  rw [this, ovl hD, ovl hD]; cases a <;> cases b <;> cases c <;> cases d <;> simp
lemma cmp_one : cmp D 1 = 1 := by
  ext a b; unfold cmp
  have : ∑ t, ∑ t', (vv D a t : ℂ) * (1 : Matrix Loc Loc ℂ) t t' * (vv D b t' : ℂ) = ((∑ t, vv D a t * vv D b t : ℝ):ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [one_apply_eq]; ring
    · intro t' _ h; rw [one_apply_ne (Ne.symm h)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this, ovl hD, one_apply]; split_ifs <;> simp
omit hD in
lemma cmp_add (A B : Matrix Loc Loc ℂ) : cmp D (A + B) = cmp D A + cmp D B := by
  ext a b; unfold cmp; rw [Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t' _ => by rw [Matrix.add_apply]; ring
lemma lft_norm (ψ : Vec (Spin L)) : ‖lft D ψ‖ = ‖ψ‖ := by
  have h := lft_ev D ψ (fun _ => 1)
  simp only [cmp_one hD] at h
  have e1 : (prodEmb (fun _ : Site L => (1 : Matrix Loc Loc ℂ)) : FOp L) = 1 := prodEmb_one
  have e2 : (prodEmb (fun _ : Site L => (1 : Matrix Bool Bool ℂ)) : SOp L) = 1 := prodEmb_one
  rw [e1, e2] at h; unfold ev at h; rw [act_one, act_one, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖lft D ψ‖^2 = ‖ψ‖^2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
lemma lft_q (ψ : Vec (Spin L)) (x : Site L) : (ev (lft D ψ) (D.qF x)).re = 0 := by
  have hp : ev (lft D ψ) (D.pS x) = ev ψ 1 := by
    unfold Local.pS emb; rw [lft_ev]; congr 1
    rw [← prodEmb_one (S := Site L) (V := Bool)]; congr 1; funext y
    split_ifs
    · rw [cmp_add, show kb D.v2 D.v2 = kb (vv D false) (vv D false) from rfl, show kb D.v4 D.v4 = kb (vv D true) (vv D true) from rfl, cmp_kb hD, cmp_kb hD]
      ext a b; cases a <;> cases b <;> simp
    · exact cmp_one hD
  have h1 : ∀ {m : Type} [Fintype m] [DecidableEq m] (v : Vec m), ev v (1 : Matrix m m ℂ) = ((‖v‖^2 : ℝ):ℂ) := by
    intro m _ _ v; unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have : ev (lft D ψ) (D.qF x) = ev (lft D ψ) 1 - ev (lft D ψ) (D.pS x) := by unfold Local.qF ev; rw [act_sub, inner_sub_right]
  rw [this, hp, h1, h1, lft_norm hD, sub_self]; rfl
lemma lft_q0 (ψ : Vec (Spin L)) (x : Site L) : act (D.qF x) (lft D ψ) = 0 := by
  have := proj_sq (qF_star (D := D) x) (qF_sq hD x) (lft D ψ)
  rw [lft_q hD] at this; exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
lemma lft_Q0 (ψ : Vec (Spin L)) (X : Finset (Site L)) : act (D.QX X) (lft D ψ) = 0 := by
  have h := QX_le hD X (lft D ψ)
  rw [Finset.sum_eq_zero fun x _ => lft_q hD ψ x] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _)))
lemma lft_bb (ψ : Vec (Spin L)) (x y : Site L) : ev (lft D ψ) ((D.bF x)ᴴ * D.bF y) = ev ψ ((bS L x)ᴴ * bS L y) := by
  have hbd : (fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0)ᴴ = fun s s' => if s = true ∧ s' = false then (1:ℂ) else 0 := by
    ext s s'; cases s <;> cases s' <;> simp [conjTranspose_apply]
  have b1 : cmp D (kb D.v2 D.v4) = fun s s' => if s = false ∧ s' = true then (1:ℂ) else 0 := cmp_kb hD false true
  have b2 : cmp D (kb D.v4 D.v2) = fun s s' => if s = true ∧ s' = false then (1:ℂ) else 0 := cmp_kb hD true false
  have b3 : cmp D (kb D.v4 D.v4) = fun s s' => if s = true ∧ s' = true then (1:ℂ) else 0 := cmp_kb hD true true
  unfold bS Local.bF
  rw [emb_star, emb_star, kb_star]
  by_cases h : x = y
  · subst h
    rw [emb_mul, emb_mul, k22 hD]
    have e : (fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0)ᴴ * (show Matrix Bool Bool ℂ from fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0) =
        fun s s' => if s = true ∧ s' = true then (1:ℂ) else 0 := by
      rw [hbd]; ext s s'; rw [mul_apply, Fintype.sum_bool]; cases s <;> cases s' <;> simp
    rw [e]; unfold emb; rw [lft_ev]; congr 2; funext z
    split_ifs
    · exact b3
    · exact cmp_one hD
  · unfold emb; rw [prodEmb_mul, prodEmb_mul, lft_ev]; congr 2; funext z
    by_cases h1 : z = x
    · subst h1; rw [if_pos rfl, if_pos rfl, if_neg h, if_neg h, mul_one, mul_one, hbd]; exact b2
    · rw [if_neg h1, if_neg h1, one_mul, one_mul]
      split_ifs
      · exact b1
      · exact cmp_one hD
lemma lft_Exch (ψ : Vec (Spin L)) : ev (lft D ψ) (Exch D.bF) = ev ψ (HX L) := by
  unfold HX Exch; rw [← neg_smul, ← neg_smul, ev_smul, ev_smul, ev_sum, ev_sum]; congr 1
  exact Finset.sum_congr rfl fun e _ => by rw [ev_add, ev_add, lft_bb hD, lft_bb hD]
lemma lft_Qop (ψ : Vec (Spin L)) : ev (lft D ψ) (Qop L) = ev ψ (nS L) := by
  rw [Qop_sum]; unfold nS; rw [ev_sum, ev_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := n_diff hD (L := L) x
  have e : (nF x : FOp L) = (D.bF x)ᴴ * D.bF x + D.qF x * nF x * D.qF x := by rw [← h]; abel
  rw [e, ev_add, lft_bb hD]
  have : ev (lft D ψ) (D.qF x * nF x * D.qF x) = 0 := by
    unfold ev; rw [act_mul, lft_q0 hD, act_zero, inner_zero_right]
  rw [this, add_zero]
end Lift

/-! ## canonical states -/
section Can
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma canon_state {ε μ : ℝ} {ω : FOp L} (h : Canon D L ε μ ω) : IsState ω := by
  rcases h with ⟨χ, -, hm, rfl⟩ | h
  · exact vst_state hm.1
  · exact normProj_state h
lemma canon_eig {ε μ : ℝ} {ω : FOp L} (h : Canon D L ε μ ω) {A : FOp L} {l : ℝ} (hA : ∀ χ ∈ GG D L ε μ, act A χ = (l:ℂ) • χ) : ex ω A = l := by
  have one : ∀ χ ∈ GG D L ε μ, ‖χ‖ = 1 → ex (vst χ) A = l := by
    intro χ hχ h1; rw [ex_vstv]; unfold ev; rw [hA χ hχ, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  rcases h with ⟨χ, hχ, hm, rfl⟩ | h
  · exact one χ hχ hm.1
  · obtain ⟨d, χ, hd, ho, hχ, -, rfl⟩ := h
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have : ex (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) A = (d:ℂ)⁻¹ * ∑ i, ex (vst (χ i)) A := by
      unfold ex; rw [smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum, smul_eq_mul]
    rw [this, Finset.sum_congr rfl fun i _ => one (χ i) (hχ i) (ho.1 i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
lemma canon_trans {ε μ : ℝ} {ω : FOp L} (h : Canon D L ε μ ω) (a : Site L) : cj (TT a) ω = ω := by
  rcases h with ⟨χ, hχ, hm, rfl⟩ | h
  · obtain ⟨z, hz⟩ := hm.2 a (TT a) (tt_impl a)
    have hzz : z * conj z = 1 := by
      have h1 : (inner ℂ (act (TT a) χ) (act (TT a) χ) : ℂ) = inner ℂ χ χ := by rw [inner_act_left, ← act_mul, (TT_im a).u2, act_one]
      rw [hz, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hm.1] at h1; rw [mul_comm]; simpa using h1
    refine mat_ext fun w => ?_
    unfold cj; rw [act_mul, act_mul, act_vst, act_vsmul, ← inner_act_left, hz, inner_smul_left, smul_smul, act_vst]; congr 1
    calc conj z * inner ℂ χ w * z = (z * conj z) * inner ℂ χ w := by ring
      _ = _ := by rw [hzz, one_mul]
  · exact low_cov (TT_im a) (cov_Hmu hD (shift_aut a) (TT_im a) ε μ) h
lemma canon_q {ε μ : ℝ} {ω : FOp L} (h : Canon D L ε μ ω) (x : Site L) : ex ω (D.qF x) = ex ω (D.qF 0) := by
  have h1 := ex_cj (TT_im x).u2 ω (D.qF 0)
  rw [canon_trans hD h, cov_q hD (TT_im x)] at h1
  rw [← h1]; congr 2; show x = 0 + x; rw [zero_add]
end Can

set_option maxHeartbeats 2000000 in
/-- **Lemma I.3** from Lemma I.1 and Lemma I.6(a) -/
theorem I_3_proof {D : Local} (hD : D.Good) {C1 ε1 Ctr : ℝ} (hC1 : 0 ≤ C1) (hCtr : 0 ≤ Ctr) (hε1 : 0 < ε1) (h1 : I_1' D C1 ε1) (h6 : I_6a) :
    ∃ C3 ε3 : ℝ, 0 ≤ C3 ∧ 0 < ε3 ∧ I_3 D Ctr C3 ε3 := by
  have hg : 0 < D.g := by
    unfold Local.g Local.aStar
    have : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
    positivity
  set C3 : ℝ := 2 / D.g * (2 * C1 + Ctr) with hC3
  have hC3n : 0 ≤ C3 := by positivity
  refine ⟨max C3 (2 * C1 + Ctr + C1 * C3), min (min ε1 1) (D.g / (2 * (C1 + 3))), le_max_of_le_left hC3n, by positivity, ?_⟩
  intro ε h0 hl
  have l1 : ε < ε1 := hl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l0 : ε < 1 := hl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have lg : ε < D.g / (2 * (C1 + 3)) := hl.trans_le (min_le_right _ _)
  refine ⟨max 4 (⌈1/ε⌉₊), fun L nz hev hL μ hμ htr ω hω => ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hN := Nn_pos (L := L)
  have hLε : 1/ε ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hNε : 1/ε ≤ Nn L * Nn L := by
    refine hLε.trans ?_; unfold Nn
    have a1 : (L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
    have a2 : (L:ℝ)^2 ≤ (L:ℝ)^2 * (L:ℝ)^2 := by nlinarith
    exact a1.trans a2
  obtain ⟨cL, a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := h1 ε h0 l1 L nz hev hL4 μ
  have st := canon_state hD hω
  set q : ℝ := (ex ω (D.qF 0)).re with hq
  have hqx : ∀ x, (ex ω (D.qF x)).re = q := fun x => by rw [canon_q hD hω x]
  have q0 : 0 ≤ q := ex_nonneg st fun v => by rw [← proj_sq (qF_star _) (qF_sq hD _)]; positivity
  have hcard : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
  have hsum : ∀ {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) →
      (∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) ≤ c) → ∑ i, ((Y i).card:ℝ) * w i ≤ Nn L * c := by
    intro k Y w c hw h
    calc _ ≤ ∑ i, ∑ x : Site L, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (Y i).card with h0 | h0
          · rw [h0]; simp
          · have h1 : (1:ℝ) ≤ (Y i).card := by exact_mod_cast h0
            have h2 : (1:ℝ) ≤ ((Y i).card:ℝ)^2 := by nlinarith
            have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Y i).card) (hw i)
            nlinarith
      _ = ∑ x : Site L, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := Finset.sum_comm
      _ ≤ ∑ x : Site L, c := Finset.sum_le_sum fun x _ => h x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have sV : ∑ i, opN (VX i) ≤ Nn L * (C1 * ε) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum X' (fun i => opN (VX i)) _ (fun i => opN_nonneg _) bV)
    have : (1:ℝ) ≤ (X' i).card := by exact_mod_cast Finset.card_pos.mpr (pV i).2.2.2
    nlinarith [opN_nonneg (VX i)]
  have sD : ∑ i, ((X i).card:ℝ) * opN (DX i) ≤ Nn L * (C1 / ε) := hsum X (fun i => opN (DX i)) _ (fun i => opN_nonneg _) bD
  -- expectation of H in a state
  have exH : ∀ τ : FOp L, IsState τ → (ex τ (Hmu D L ε μ)).re = cL + ∑ x, (ex τ (a x)).re + (ex τ (Exch D.bF)).re - μ * (ex τ (Qop L)).re
      + ∑ i, (ex τ (DX i)).re + ∑ i, (ex τ (VX i)).re := by
    intro τ hτ
    rw [e]; simp only [ex_add', ex_sub', ex_smul', ex_sum', ex_one hτ, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
  have bV' : ∀ τ : FOp L, IsState τ → |∑ i, (ex τ (VX i)).re| ≤ Nn L * (C1 * ε) := by
    intro τ hτ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans sV)
    have := ex_sand hτ (Q := 1) (A := VX i) conjTranspose_one (one_mul 1) (by rw [one_mul, mul_one])
    rwa [ex_one hτ, Complex.one_re, mul_one] at this
  -- upper bound on the minimum
  have up : gs (Hmu D L ε μ) ≤ cL + eX L μ + Nn L * (C1 * ε) := by
    have hh : Herm (HX L - (μ:ℂ) • nS L) := by
      refine Herm.sub ?_ (Herm.rsmul (Herm.sum _ fun x => herm_self _) μ)
      unfold HX Exch
      have : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
      rw [this]; refine (Herm.rsmul (Herm.sum _ fun l => ?_) _).neg
      have := herm_symm ((bS L l.fst)ᴴ * bS L l.snd); rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
    obtain ⟨ψ, ψ1, ψ2⟩ := gs_att hh
    have n1 : ‖lft D ψ‖ = 1 := by rw [lft_norm hD, ψ1]
    have h := exH _ (vst_state n1)
    simp only [ex_vstv] at h
    have za : ∀ x, (ev (lft D ψ) (a x)).re = 0 := by
      intro x; rw [(pa x).2.2.2.1]; unfold ev; rw [act_mul, lft_q0 hD, act_zero, inner_zero_right]; rfl
    have zD : ∀ i, (ev (lft D ψ) (DX i)).re = 0 := by
      intro i; rw [(pD i).2.2.2]; unfold ev; rw [act_mul, lft_Q0 hD, act_zero, inner_zero_right]; rfl
    simp only [za, zD, Finset.sum_const_zero, add_zero] at h
    rw [lft_Exch hD, lft_Qop hD] at h
    have h2 : (ev ψ (HX L - (μ:ℂ) • nS L)).re = (ev ψ (HX L)).re - μ * (ev ψ (nS L)).re := by
      have : ev ψ (HX L - (μ:ℂ) • nS L) = ev ψ (HX L) - (μ:ℂ) * ev ψ (nS L) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
      rw [this, Complex.sub_re, Complex.re_ofReal_mul]
    rw [h2] at ψ2
    have h3 := bV' _ (vst_state n1); simp only [ex_vstv] at h3
    have h4 := gs_le (Hmu D L ε μ) _ n1
    rw [h] at h4
    have h5 : gs (HX L - (μ:ℂ) • nS L) = eX L μ := rfl
    rw [h5] at ψ2
    linarith [(abs_le.mp h3).2]
  -- lower bound in `ω`
  have EH : (ex ω (Hmu D L ε μ)).re = secMin L (Hmu D L ε μ) := by rw [canon_eig hD hω fun χ hχ => hχ.2]; rfl
  have EQ : (ex ω (Qop L)).re = Nn L / 2 := by rw [canon_eig hD hω fun χ hχ => Q_sec hχ.1]; rfl
  obtain ⟨f1, -, -, f4, -, f6⟩ := I_2_proof hD L nz hev ω st
  have lowA : D.g / ε^2 * (Nn L * q) ≤ ∑ x, (ex ω (a x)).re := by
    have : ∀ x, D.g / ε^2 * q ≤ (ex ω (a x)).re := by
      intro x
      have := ex_nonneg st (A := a x - ((D.g / ε^2 : ℝ):ℂ) • D.qF x) fun v => by
        have e1 : ev v (a x - ((D.g / ε^2 : ℝ):ℂ) • D.qF x) = ev v (a x) - ((D.g / ε^2 : ℝ):ℂ) * ev v (D.qF x) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
        rw [e1, Complex.sub_re, Complex.re_ofReal_mul]; linarith [(pa x).2.2.2.2 v]
      rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul, hqx] at this; linarith
    calc _ = ∑ x : Site L, D.g / ε^2 * q := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => this x
  have lowD : |∑ i, (ex ω (DX i)).re| ≤ Nn L * (C1 / ε) * q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, ((X i).card:ℝ) * opN (DX i) * q := by
          refine Finset.sum_le_sum fun i _ => ?_
          have s1 := ex_sand st (QX_herm D (X i)) (QX_sq hD (X i)) (pD i).2.2.2
          have s2 := ex_nonneg st (A := ∑ x ∈ X i, D.qF x - D.QX (X i)) fun v => by
            have e1 : ev v (∑ x ∈ X i, D.qF x - D.QX (X i)) = ∑ x ∈ X i, ev v (D.qF x) - ev v (D.QX (X i)) := by
              unfold ev; rw [act_sub, inner_sub_right, act_sum, inner_sum]
            rw [e1, Complex.sub_re, Complex.re_sum, ← proj_sq (QX_herm D (X i)) (QX_sq hD (X i))]; linarith [QX_le hD (X i) v]
          rw [ex_sub', ex_sum', Complex.sub_re, Complex.re_sum, Finset.sum_congr rfl fun x _ => hqx x, Finset.sum_const, nsmul_eq_mul] at s2
          have := mul_le_mul_of_nonneg_left (show (ex ω (D.QX (X i))).re ≤ (X i).card * q by linarith) (opN_nonneg (DX i))
          linarith
      _ = (∑ i, ((X i).card:ℝ) * opN (DX i)) * q := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right sD q0
  have hV := bV' ω st
  have hE := exH ω st
  rw [EH, EQ] at hE
  -- `ω^fill`
  have fl : eX L μ ≤ (ex (fill D ω) (HX L)).re - μ * (ex (fill D ω) (nS L)).re := by
    have := ex_ge_gs f1 (HX L - (μ:ℂ) • nS L)
    rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul] at this; exact this
  have fc : |(ex (fill D ω) (nS L)).re - Nn L / 2| ≤ 3 * (Nn L * q) := by
    have h := (Complex.abs_re_le_norm _).trans f6
    rw [Complex.sub_re, EQ, Finset.sum_congr rfl fun x _ => hqx x, Finset.sum_const, nsmul_eq_mul, hcard] at h; exact h
  rw [f4] at fl
  have hmuq : |μ * ((ex (fill D ω) (nS L)).re - Nn L / 2)| ≤ 3 * (Nn L * q) := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans fc
  have tr2 := htr.2
  set F : ℝ := (ex ω (Exch D.bF)).re with hF
  -- first claim
  have hCN : Ctr / Nn L ≤ Nn L * (Ctr * ε) := by
    rw [div_le_iff₀ hN]
    have : 1 ≤ Nn L * Nn L * ε := by rw [div_le_iff₀ h0] at hNε; exact hNε
    nlinarith
  have k1 : D.g / ε^2 * (Nn L * q) ≤ 2 * (Nn L * (C1 * ε)) + Nn L * (Ctr * ε) + 3 * (Nn L * q) + Nn L * (C1 / ε) * q := by
    have a1 := (abs_le.mp lowD).1; have a2 := (abs_le.mp hV).1; have a3 := (abs_le.mp hmuq).1
    have a4 : μ * ((ex (fill D ω) (nS L)).re - Nn L / 2) = μ * (ex (fill D ω) (nS L)).re - μ * (Nn L / 2) := by ring
    rw [a4] at a3
    linarith
  have k2 : D.g / ε^2 * q ≤ (2 * C1 + Ctr) * ε + (3 + C1 / ε) * q := by
    have : Nn L * (D.g / ε^2 * q) ≤ Nn L * ((2 * C1 + Ctr) * ε + (3 + C1 / ε) * q) := by linarith
    exact le_of_mul_le_mul_left this hN
  have k3 : 3 + C1 / ε ≤ D.g / ε^2 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at lg
    rw [div_div, le_div_iff₀ (by positivity)]
    have : (3 + C1 / ε) * (ε^2 * 2) = 6 * ε^2 + 2 * C1 * ε := by field_simp; ring
    rw [this]; nlinarith
  have k4 : q ≤ C3 * ε^2 * ε := by
    have a1 : D.g / ε^2 / 2 * q ≤ (2 * C1 + Ctr) * ε := by nlinarith [mul_le_mul_of_nonneg_right k3 q0]
    have a2 : D.g * q ≤ 2 * (2 * C1 + Ctr) * ε * ε^2 := by
      have : D.g / ε^2 / 2 * q = D.g * q / (2 * ε^2) := by field_simp
      rw [this, div_le_iff₀ (by positivity)] at a1; linarith
    have a3 : C3 * ε^2 * ε = 2 * (2 * C1 + Ctr) * ε * ε^2 / D.g := by rw [hC3]; field_simp
    rw [a3, le_div_iff₀ hg]; linarith
  constructor
  · intro x; rw [hqx]
    exact k4.trans (by gcongr; exact le_max_left _ _)
  · rw [f4]
    obtain ⟨v, v1, v2, v3⟩ := h6 L nz hev hL4
    have t1 : eX L μ ≤ EX L - μ * (Nn L / 2) := by
      have h := gs_le (HX L - (μ:ℂ) • nS L) v v1
      have nv : act (nS L) v = ((Nn L / 2 : ℝ):ℂ) • v := by
        rw [nS_diag]; ext s
        rw [act_apply, Finset.sum_eq_single s, PiLp.smul_apply, smul_eq_mul, diagonal_apply_eq]
        · by_cases hz : v s = 0
          · simp [hz]
          · have := v3 s hz
            have h2 : (2:ℝ) * occ s = (L:ℝ)^2 := by exact_mod_cast this
            congr 2; unfold Nn; linarith
        · intro b _ hb; rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have e1 : (ev v (HX L - (μ:ℂ) • nS L)).re = EX L - μ * (Nn L / 2) := by
        have : ev v (HX L - (μ:ℂ) • nS L) = ((EX L - μ * (Nn L / 2) : ℝ):ℂ) := by
          unfold ev; rw [act_sub, act_smul, v2, nv, smul_smul, ← sub_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; push_cast; simp
        rw [this, Complex.ofReal_re]
      rw [e1] at h; exact h
    have a1 := (abs_le.mp lowD).1; have a2 := (abs_le.mp hV).1
    have a0 : 0 ≤ ∑ x, (ex ω (a x)).re := le_trans (by positivity) lowA
    have a3 : Nn L * (C1 / ε) * q ≤ Nn L * (C1 * C3) * ε := by
      calc _ ≤ Nn L * (C1 / ε) * (C3 * ε^2 * ε) := mul_le_mul_of_nonneg_left k4 (by positivity)
        _ = Nn L * (C1 * C3) * ε * ε := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) l0.le
    have a5 : F ≤ EX L + (2 * C1 + Ctr + C1 * C3) * ε * Nn L := by linarith
    refine a5.trans ?_
    have : (2 * C1 + Ctr + C1 * C3) * ε * Nn L ≤ max C3 (2 * C1 + Ctr + C1 * C3) * ε * Nn L := by gcongr; exact le_max_right _ _
    linarith
#print axioms I_3_proof
end FH.HR
