/-
FH.HX_H18: **Lemma H.18** (`H_18_proof`) and its form without failures (`H_18_pure_proof`).
-/
import FH.HX_Pol

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section A
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma site_id (x : Site L) : D.bF x * D.bF x = (0 : FOp L) ∧ D.bF x * (D.bF x)ᴴ * D.bF x = (D.bF x : FOp L) ∧ D.bF x * (D.bF x)ᴴ + (D.bF x)ᴴ * D.bF x = (D.pS x : FOp L) := by
  have e : (D.bF x : FOp L)ᴴ = emb x (kb D.v4 D.v2) := by unfold Local.bF; rw [emb_star, kb_star]
  rw [e]; unfold Local.bF Local.pS
  refine ⟨?_, ?_, ?_⟩
  · rw [emb_mul, k42 hD]; have := emb_smul x 0 (0 : Matrix Loc Loc ℂ); simpa using this
  · rw [emb_mul, emb_mul, k44 hD, k22 hD]
  · rw [emb_mul, emb_mul, k44 hD, k22 hD, emb_add]
/-- `z_x = b b† - b† b` -/
def zz (D : Local) (x : Site L) : FOp L := D.bF x * (D.bF x)ᴴ - (D.bF x)ᴴ * D.bF x
lemma zz_o (x : Site L) : opN (zz D x) ≤ 1 := by
  obtain ⟨a, b, c⟩ := site_id hD x
  have a' : (D.bF x : FOp L)ᴴ * (D.bF x)ᴴ = 0 := by rw [← conjTranspose_mul, a, conjTranspose_zero]
  have h : (zz D x)ᴴ = zz D x := by unfold zz; simp [conjTranspose_mul]
  have sq : zz D x * zz D x = (D.pS x : FOp L) := by
    rw [← pS_sq hD, ← c]; unfold zz
    set β := (D.bF x : FOp L); set β' := (D.bF x : FOp L)ᴴ
    have : (β * β' - β' * β) * (β * β' - β' * β) - (β * β' + β' * β) * (β * β' + β' * β) = -2 • (β * (β' * β') * β + β' * (β * β) * β') := by noncomm_ring
    rw [a, a'] at this; simp at this; exact sub_eq_zero.mp this
  have op : opN (D.pS x : FOp L) ≤ 1 := by
    refine opN_le zero_le_one fun v => ?_
    have s := proj_sq (pS_star (D := D) x) (pS_sq hD x) v
    have t : (ev v (D.pS x)).re ≤ ‖v‖ * ‖act (D.pS x) v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [← s] at t; rw [one_mul]
    by_contra hc; push_neg at hc
    nlinarith [norm_nonneg v]
  refine opN_le zero_le_one fun v => ?_
  have e := evsq h v
  rw [sq] at e
  have t : (ev v (D.pS x)).re ≤ ‖v‖ * ‖act (D.pS x) v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have t2 : ‖act (D.pS x) v‖ ≤ ‖v‖ := (norm_act_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) op)
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [← e]; nlinarith [norm_nonneg v]
omit hD in
lemma bp0 : bp D.bF 0 = ((Nn L)⁻¹ : ℂ) • ∑ x, (D.bF x : FOp L) := by
  unfold bp; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul]
/-- cross terms vanish -/
lemma crossT (A A' : Site L → FOp L) (h : ∀ x y, x ≠ y → A x * A' y = A' y * A x) : (∑ x, A x) * (∑ x, A' x) - (∑ x, A' x) * (∑ x, A x) = ∑ x, (A x * A' x - A' x * A x) := by
  have : (∑ x, A x) * (∑ x, A' x) - (∑ x, A' x) * (∑ x, A x) = brk (∑ x, A x) (∑ x, A' x) := rfl
  rw [this, brk_suml]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [brk_sumr, Finset.sum_eq_single x]
  · rfl
  · intro y _ hy; unfold brk; rw [h x y (Ne.symm hy), sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem pol (hL : 1 ≤ Nn L) : Pol (bp D.bF 0 : FOp L) (((Nn L)⁻¹ : ℂ) • ∑ x, zz D x) (Nn L)⁻¹ := by
  have hN := Nn_pos (L := L)
  have nN : ‖((Nn L)⁻¹ : ℂ)‖ = (Nn L)⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have I := inst hD (L := L)
  have cr : star ((Nn L)⁻¹ : ℂ) = ((Nn L)⁻¹ : ℂ) := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨inv_pos.mpr hN, inv_le_one_of_one_le₀ hL, I.le _ I.b, ?_, ?_, ?_, ?_⟩
  · refine (opN_smul' _ _).trans ?_
    rw [nN, inv_mul_le_iff₀ hN, mul_one]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => zz_o hD x).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_N]
  · have c := crossT hD (fun x => (D.bF x : FOp L)) (fun x => (D.bF x)ᴴ) fun x y h => bb hD x y h
    rw [bp0, conjTranspose_smul, conjTranspose_sum, cr, smul_mul_smul_comm, smul_mul_smul_comm, ← sub_eq_iff_eq_add', ← smul_sub, c, smul_smul]
    congr 1; push_cast; ring
  · have c := crossT hD (fun x => zz D x) (fun x => (D.bF x : FOp L)) fun x y h => by
      have e1 : (D.bF x : FOp L) * D.bF y = D.bF y * D.bF x := by unfold Local.bF; exact emb_comm h _ _
      have e2 : (D.bF x : FOp L)ᴴ * D.bF y = D.bF y * (D.bF x)ᴴ := (bb hD y x (Ne.symm h)).symm
      show zz D x * D.bF y = D.bF y * zz D x
      unfold zz; rw [sub_mul, mul_sub, mul_assoc, e2, ← mul_assoc, e1, mul_assoc, mul_assoc _ᴴ, e1, ← mul_assoc _ᴴ, e2, mul_assoc]
    have t : ∀ x, zz D x * D.bF x - D.bF x * zz D x = (2:ℂ) • (D.bF x : FOp L) := fun x => by
      obtain ⟨a, b, -⟩ := site_id hD x
      unfold zz; rw [sub_mul, mul_sub, b, mul_assoc _ᴴ, a, mul_zero, sub_zero, ← mul_assoc, a, zero_mul, zero_sub, ← mul_assoc, b, two_smul]; abel
    simp only [t] at c
    have h1 : ∀ (A : FOp L) (z : ℂ), A * (z • (1 : FOp L)) = z • A := fun A z => by rw [mul_smul_comm, mul_one]
    rw [bp0, mul_add, h1, smul_mul_smul_comm, smul_mul_smul_comm, ← sub_eq_iff_eq_add', ← smul_sub, c, ← Finset.smul_sum, smul_smul, smul_smul]
    congr 1; push_cast; ring
  · rw [conjTranspose_smul, conjTranspose_sum, cr]; congr 1
    exact Finset.sum_congr rfl fun x _ => by unfold zz; simp [conjTranspose_mul]
/-! ## quantum numbers -/
lemma b_cc {x : Site L} {s s' : Fock L} (h : (D.bF x : FOp L) s s' ≠ 0) : (cnt nup s' : ℤ) = cnt nup s + 1 ∧ (cnt ndn s' : ℤ) = cnt ndn s + 1 := by
  unfold Local.bF at h; rw [emb_entry] at h
  split_ifs at h with hy
  · have h4 : D.v4 (s' x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have h2 : D.v2 (s x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have a := hD.four _ h4; have c := hD.two _ h2
    have hq : ∀ f : Loc → ℕ, cnt f s + f (s' x) = cnt f s' + f (s x) := by
      intro f; unfold cnt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => f (s' y)) (Finset.mem_univ x)]
      rw [Finset.sum_congr rfl fun y hy' => by rw [hy y (Finset.ne_of_mem_erase hy')]]; ring
    have q1 := hq nup; have q2 := hq ndn
    rw [a.1, c.1] at q1; rw [a.2, c.2] at q2
    constructor <;> omega
  · exact absurd rfl h
lemma B_cc {s s' : Fock L} (h : (bp D.bF 0 : FOp L) s s' ≠ 0) : (cnt nup s' : ℤ) = cnt nup s + 1 ∧ (cnt ndn s' : ℤ) = cnt ndn s + 1 := by
  rw [bp0, Matrix.smul_apply, Matrix.sum_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact b_cc hD hx
omit hD in
lemma act_ne {A : FOp L} {v : Vec (Fock L)} {s : Fock L} (h : act A v s ≠ 0) : ∃ s', A s s' ≠ 0 ∧ v s' ≠ 0 := by
  rw [act_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
lemma Cn_B {v : Vec (Fock L)} {a b : ℤ} (h : Cnts v a b) : Cnts (act (bp D.bF 0) v) (a-1) (b-1) := fun s hs => by
  obtain ⟨t, h1, h2⟩ := act_ne hs; have := B_cc hD h1; have := h t h2; constructor <;> omega
lemma Cn_Bs {v : Vec (Fock L)} {a b : ℤ} (h : Cnts v a b) : Cnts (act (bp D.bF 0)ᴴ v) (a+1) (b+1) := fun s hs => by
  obtain ⟨t, h1, h2⟩ := act_ne hs; rw [conjTranspose_apply] at h1; have := B_cc hD (star_ne_zero.mp h1); have := h t h2; constructor <;> omega
lemma Cn_f {v : Vec (Fock L)} {a b : ℤ} (h : Cnts v a b) (f : ℝ → ℂ) : Cnts (act (HI.fcal ((bp D.bF 0)ᴴ * bp D.bF 0) f) v) a b := fun s hs => by
  obtain ⟨t, h1, h2⟩ := act_ne hs
  have c : Cons (((bp D.bF 0)ᴴ * bp D.bF 0 : FOp L)) := Cons.of_entry fun s s' h => by
    rw [mul_apply] at h; obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hu; rw [conjTranspose_apply] at h1
    have a := B_cc hD (star_ne_zero.mp h1); have b := B_cc hD (right_ne_zero_of_mul hu)
    unfold cc2; ext <;> simp only <;> omega
  have e := (c.fcal f).entry h1
  unfold cc2 at e; rw [Prod.mk.injEq] at e
  rw [e.1, e.2]; exact h t h2
/-- eigenvector of the translations, not normalised -/
def Mo (v : Vec (Fock L)) : Prop := ∀ a U, Implements L (fun x => x + a) U → ∃ z : ℂ, act U v = z • v
lemma U_B {a : Site L} {U : FOp L} (h : Implements L (fun x => x + a) U) : U * bp D.bF 0 = bp D.bF 0 * U ∧ U * (bp D.bF 0)ᴴ = (bp D.bF 0)ᴴ * U := by
  have e : U = TT a := im_unique (Implements.im h) (TT_im a) h.2.2 (TT_vac a)
  have c := cj_bp hD a 0
  rw [chi_symm, chi_zero, one_smul, ← e] at c
  have hu : Uᴴ * U = 1 := by rw [e]; exact (TT_im a).u2
  have h1 : U * bp D.bF 0 = bp D.bF 0 * U := by
    calc _ = cj U (bp D.bF 0) * U := by unfold cj; rw [mul_assoc, hu, mul_one]
      _ = _ := by rw [c]
  have h3 : bp D.bF 0 * Uᴴ = Uᴴ * bp D.bF 0 := by
    calc _ = Uᴴ * (U * bp D.bF 0) * Uᴴ := by rw [← mul_assoc, hu, one_mul]
      _ = _ := by rw [h1, mul_assoc, mul_assoc, h.1, mul_one]
  refine ⟨h1, ?_⟩
  have := congrArg conjTranspose h3; rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
omit hD in
lemma Mo.act {v : Vec (Fock L)} (h : Mo v) {T : FOp L} (hT : ∀ a U, Implements L (fun x => x + a) U → U * T = T * U) : Mo (HI.act T v) := fun a U hU => by
  obtain ⟨z, hz⟩ := h a U hU
  exact ⟨z, by rw [← act_mul, hT a U hU, act_mul, hz, act_vsmul]⟩
end A

section M
variable {D : Local} (hD : D.Good)
include hD
/-- `f(P)`, `V`, `V†` are in the class -/
lemma InF (m0 : ℝ) {L : ℕ} [NeZero L] : (∃ i ≤ 2, InN D 1 {ff m0, ll m0} i (Fp m0 (bp D.bF 0 : FOp L))) ∧ (∃ i ≤ 2, InN D 1 {ff m0, ll m0} i (Vp m0 (bp D.bF 0 : FOp L))) ∧
    (∃ i ≤ 2, InN D 1 {ff m0, ll m0} i (Vp m0 (bp D.bF 0 : FOp L))ᴴ) := by
  have I := inst hD (L := L)
  have a : InN D 1 {ff m0, ll m0} 1 (Fp m0 (bp D.bF 0 : FOp L)) := by have := InN.fn (D := D) (C0 := 1) (𝒢 := {ff m0, ll m0}) (L := L) InN.one (g := ff m0) (by simp); rwa [mul_one] at this
  have b : InN D 1 {ff m0, ll m0} 1 (HI.fcal ((bp D.bF 0)ᴴ * bp D.bF 0 : FOp L) fun t => (ll m0 t : ℂ)) := by have := InN.fn (D := D) (C0 := 1) (𝒢 := {ff m0, ll m0}) (L := L) InN.one (g := ll m0) (by simp); rwa [mul_one] at this
  have c : InN D 1 {ff m0, ll m0} 1 (bp D.bF 0 : FOp L)ᴴ := by have := InN.sum (D := D) (C0 := 1) (𝒢 := {ff m0, ll m0}) (L := L) InN.one I.bs; rwa [mul_one] at this
  refine ⟨⟨1, by norm_num, a⟩, ⟨2, le_rfl, InN.sum b I.b⟩, ⟨2, le_rfl, ?_⟩⟩
  unfold Vp; rw [conjTranspose_mul, ll_star]; exact InN.fn c (by simp)
omit hD in
lemma N1 {L : ℕ} (h : 4 ≤ L) : 1 ≤ Nn L := by
  have : (4:ℝ) ≤ L := by exact_mod_cast h
  unfold Nn; nlinarith
set_option maxHeartbeats 1000000 in
/-- **Lemma H.18** -/
theorem H_18_proof : ∃ ε1 : ℝ, 0 < ε1 ∧ ∀ m0 : ℝ, 0 < m0 → ∀ C1 : ℝ, ∃ C cm : ℝ, 0 ≤ C ∧ H_18 D ε1 m0 C1 C cm := by
  obtain ⟨C3, e3, c3, he3, he3', h3⟩ := H_3_proof hD
  obtain ⟨e5, he5, h5⟩ := H_5_proof hD
  refine ⟨min e3 e5, lt_min he3 he5, fun m0 hm C1 => ?_⟩
  obtain ⟨C5', h5⟩ := h5 1 {ff m0, ll m0} 2 (Set.toFinite _) (by rintro g (rfl | rfl); exacts [ff_s hm, ll_s hm])
  set C5 := max C5' 0 with hC5
  have c5 : 0 ≤ C5 := le_max_right _ _
  set R := 1 + 2 / m0 * (C3 * (1 + |C1|)) with hR
  have R0 : 0 ≤ R := by positivity
  refine ⟨(2 / m0 + 6) * (C5 * R), m0 / 300, by positivity, by positivity, fun ε h0 hl L nz hev hL4 μ hμ ψ E a b h1 hE hc hex hP => ?_⟩
  have hN := Nn_pos (L := L)
  have hN1 := N1 hL4
  have l3 := hl.trans (min_le_left _ _)
  have l1 : ε ≤ 1 := l3.trans he3'
  set K := Hmu D L ε μ
  set g := gs K
  have failψ : ∑ x, ‖act (D.qF x : FOp L) ψ‖^2 ≤ Nn L * (C3 * ε^2 * (1 + |C1|)) := by
    have a1 := ((h3 ε h0 l3 L nz hev hL4 μ hμ).1 _ (vst_state h1)).1
    unfold failD excess at a1
    simp only [ex_vstv, ← proj_sq (qF_star (D := D) _) (qF_sq hD _)] at a1
    have e : (ev ψ K).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
    have e' : (ev ψ (Hmu D L ε μ)).re = E := e
    rw [e', inv_mul_le_iff₀ hN] at a1
    refine a1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add l1 ?_) (by positivity)) hN.le)
    rw [div_le_iff₀ hN]
    have : E - gs (Hmu D L ε μ) ≤ |C1| := hex.trans (le_abs_self _)
    nlinarith [abs_nonneg C1]
  have qb : ∀ x, (D.qF x : FOp L) * bp D.bF 0 = bp D.bF 0 * D.qF x ∧ (D.qF x : FOp L) * (bp D.bF 0)ᴴ = (bp D.bF 0)ᴴ * D.qF x := fun x => by
    have e : ∀ y : Site L, D.qF x * D.bF y = D.bF y * (D.qF x : FOp L) := fun y => by
      by_cases h : x = y
      · subst h; rw [q_b hD, b_q hD]
      · rw [qF_emb hD]; unfold Local.bF; exact emb_comm h _ _
    have e' : (D.qF x : FOp L) * bp D.bF 0 = bp D.bF 0 * D.qF x := by rw [bp0, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun y _ => e y
    refine ⟨e', ?_⟩
    have := congrArg conjTranspose e'; rw [conjTranspose_mul, conjTranspose_mul, qF_star] at this; exact this.symm
  obtain ⟨i1, i2, i3⟩ := InF hD m0 (L := L)
  obtain ⟨ζ, hζ⟩ := polLad (pol hD hN1) hm (K := K) (ψ := ψ) (E := E) (g := g) (k := C5 / Nn L * R) h1 hE (Hmu_herm D L ε μ) hP
    (fun r v => Cnts v (a + r) (b + r) ∧ (IsMom L ψ → Mo v)) ⟨by simpa using hc, fun h => h.2⟩
    (fun r v f h => ⟨Cn_f hD h.1 f, fun hh => (h.2 hh).act fun a U hU => (fcal_comm (P_he _) f (by rw [mul_assoc, ← (U_B hD hU).1, ← mul_assoc, ← (U_B hD hU).2, mul_assoc])).symm⟩)
    (fun r v h => ⟨by have := Cn_B hD h.1; rwa [show a + r - 1 = a + (r-1) by ring, show b + r - 1 = b + (r-1) by ring] at this, fun hh => (h.2 hh).act fun a U hU => (U_B hD hU).1⟩)
    (fun r v h => ⟨by have := Cn_Bs hD h.1; rwa [show a + r + 1 = a + (r+1) by ring, show b + r + 1 = b + (r+1) by ring] at this, fun hh => (h.2 hh).act fun a U hU => (U_B hD hU).2⟩)
    (fun r v z h => ⟨fun s hs => h.1 s (right_ne_zero_of_mul (by simpa using hs)), fun hh a U hU => by obtain ⟨w, hw⟩ := h.2 hh a U hU; exact ⟨w, by rw [act_vsmul, hw, smul_comm]⟩⟩)
    (fun x : Site L => D.qF x) (fun x => (qb x).1) (fun x => (qb x).2) (fun r v hv _ => gs_le K v hv)
    (fun r v hv _ hq => by
      have fv : 1 + failD D (vst v) / ε ≤ R := by
        have a1 : failD D (vst v) ≤ 2 / m0 * (C3 * ε^2 * (1 + |C1|)) := by
          unfold failD; simp only [ex_vstv, ← proj_sq (qF_star (D := D) _) (qF_sq hD _)]
          rw [inv_mul_le_iff₀ hN]
          refine (Finset.sum_le_sum fun x _ => hq x).trans ?_
          rw [← Finset.mul_sum]
          calc _ ≤ 2 / m0 * (Nn L * (C3 * ε^2 * (1 + |C1|))) := mul_le_mul_of_nonneg_left failψ (by positivity)
            _ = _ := by ring
        rw [hR]; refine add_le_add le_rfl ?_
        rw [div_le_iff₀ h0]; refine a1.trans ?_
        have t : ε^2 ≤ ε := by nlinarith
        calc _ = 2/m0 * (C3 * (1 + |C1|)) * ε^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)
      have f0 : 0 ≤ 1 + failD D (vst v) / ε := by
        have : 0 ≤ failD D (vst v) := mul_nonneg (inv_pos.mpr hN).le (Finset.sum_nonneg fun x _ => q_nn hD (vst_state hv) x)
        positivity
      have u := fun U U' hU hU' => h5 ε h0 (hl.trans (min_le_right _ _)) L nz hev hL4 μ hμ (vst v) (vst_state hv) U U' hU hU'
      have fin : C5' / Nn L * (1 + failD D (vst v) / ε) ≤ C5 / Nn L * R :=
        mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hN.le) fv f0 (by positivity)
      have a1 := u _ _ i1 i1; have a2 := u _ _ i3 i2
      rw [ex_vstv] at a1 a2
      exact ⟨a1.trans fin, a2.trans fin⟩)
  refine ⟨ζ, fun r hr => ?_⟩
  obtain ⟨z1, z2, z3⟩ := hζ r (by rw [div_inv_eq_mul]; exact hr)
  refine ⟨z1, z2.1, sub_nonneg.mpr (gs_le K _ z1), z3.trans (le_of_eq ?_), fun hh => ⟨z1, z2.2 hh⟩⟩
  field_simp
end M
#print axioms H_18_proof
end FH.HX
