/-
FH.HX_UE: the second difference in the tilt of the rotated Hamiltonian (`gH_d2`), see FH.HX_UD.
-/
import FH.HX_UD

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

section one
variable {n : Type} [Fintype n] [DecidableEq n]
/-- second difference -/
def dd (A B Z : Matrix n n ℂ) : Matrix n n ℂ := A + B - Z - Z
lemma dr_1 (S A : Matrix n n ℂ) : dr S A = A + tl 1 S A := by unfold tl psum; simp [adn]
lemma dr_2 (S A : Matrix n n ℂ) : dr S A = A - brk S A + tl 2 S A := by unfold tl psum; simp [adn, Finset.sum_range_succ, sub_eq_add_neg]; abel
lemma dr_0 (S A : Matrix n n ℂ) : tl 0 S A = dr S A := by unfold tl psum; simp
end one
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
lemma Lt.dm {J : Type} [Fintype J] {s1 s2 s0 : J → Matrix (S → Loc) (S → Loc) ℂ} {X : J → Finset S} {k c : ℕ} {σ δ δ' : ℝ} (h : Lt o s1 s2 s0 X k c σ δ) (h0 : 0 ≤ δ) (h1 : δ ≤ δ') : Lt o s1 s2 s0 X k c σ δ' :=
  ⟨h.a1, h.a2, h.a0, h.k1, h.card, h.cnt, fun i => (h.t i).mono h0 le_rfl h1⟩
/-- remainders of the site terms and of the edge terms -/
def RH (A1 A2 : MM) : MM →ₗ[ℂ] MM := LinearMap.id.comp (tlL 2 A1) + (LinearMap.id.comp (tlL 1 A2)).comp (tlL 0 A1)
def RW (A1 A2 : MM) : MM →ₗ[ℂ] MM := LinearMap.id.comp (tlL 1 A1) + (LinearMap.id.comp (tlL 1 A2)).comp (tlL 0 A1)
lemma RH_ap (A1 A2 h : MM) : dr A2 (dr A1 h) = h - brk A1 h + RH A1 A2 h := by
  rw [dr_1 A2]; unfold RH
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, tlL_ap, dr_0]
  nth_rewrite 1 [dr_2 A1 h]; abel
lemma RW_ap (A1 A2 h : MM) : dr A2 (dr A1 h) = h + RW A1 A2 h := by
  rw [dr_1 A2]; unfold RW
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, tlL_ap, dr_0]
  nth_rewrite 1 [dr_1 A1 h]; abel
def drM (A1 A2 : MM) : MM →ₗ[ℂ] MM := (tlL 0 A2).comp (tlL 0 A1)
lemma drM_ap (A1 A2 h : MM) : drM A1 A2 h = dr A2 (dr A1 h) := by unfold drM; rw [LinearMap.comp_apply, tlL_ap, tlL_ap, dr_0, dr_0]
def a1T (D : Local) (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) (ε : ℝ) (θ : I → ℝ) : MM := -((ε:ℂ) • gS1 D o fs sn θ)
def a2T (D : Local) (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) (ε : ℝ) (θ : I → ℝ) : MM := -(((ε^2:ℝ):ℂ) • gS2 D o fs sn θ)
/-- `∑_e Q_e W_e Q_e` -/
def QWQ (D : Local) {I : Type} (fs sn : I → S) (e : I) (W : MM) : MM := D.QX (gs2 fs sn e) * W * D.QX (gs2 fs sn e)
def k1 (D : Local) : ℝ := 16 * 112 * 32 * aT D.r
def k2 (D : Local) : ℝ := 16 * 256 * aS D
/-- constant of the remainder -/
def cRe (D : Local) : ℝ := 36 * (opN (hl D) * (4 * k1 D ^ 2 + 16 * k2 D) + 4 * ((8 * k1 D + 64 * k2 D) * aT D.r))

section L
variable {D : Local} (hD : D.Good) (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn) {θ : I → ℝ} {β ε : ℝ} (b0 : 0 ≤ β) (hθ : ∀ e, |θ e| ≤ β) (hβ : β ≤ 1)
  (e0 : 0 < ε) (e1 : ε ≤ 1) (h1 : ε * k1 D ≤ 1/2) (h2 : ε * k2 D ≤ 1/2)
include hD ho hG in
/-- the expansion -/
lemma gH_exp (θ : I → ℝ) (ε : ℝ) : gH D o fs sn θ ε = (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) • (∑ x, D.hx o x + (ε:ℂ) • ∑ e, QWQ D fs sn e (gW D o fs sn θ e) +
    (∑ x, RH (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) (D.hx o x) + (ε:ℂ) • ∑ e, RW (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) (gW D o fs sn θ e)) - ((ε^2 : ℝ):ℂ) • gPhi D fs sn) := by
  have c : gU D o fs sn θ ε * gHel D o fs sn θ ε * gV D o fs sn θ ε = drM (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) (gHel D o fs sn θ ε) := by
    rw [drM_ap]; unfold dr gU gV a1T a2T; rw [neg_neg, neg_neg]; simp only [mul_assoc]
  unfold gH; rw [c]; congr 2
  unfold gHel; rw [map_add, map_smul, map_sum, map_sum]; simp only [drM_ap]
  rw [Finset.sum_congr rfl fun x _ => RH_ap _ _ (D.hx o x), Finset.sum_congr rfl fun e _ => RW_ap _ _ (gW D o fs sn θ e)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have b : ∑ x, brk (a1T D o fs sn ε θ) (D.hx o x) = (ε:ℂ) • ∑ e, D.offX (gs2 fs sn e) (gW D o fs sn θ e) := by
    have := brS1 hD ho (fs := fs) (sn := sn) θ
    calc _ = (-(ε:ℂ)) • brk (gS1 D o fs sn θ) (∑ x, D.hx o x) := by
          rw [← brk_sumr]; unfold a1T brk; rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, neg_smul]
      _ = _ := by rw [this, smul_neg, neg_smul, neg_neg]
  rw [b, show ∑ e, QWQ D fs sn e (gW D o fs sn θ e) = ∑ e, gW D o fs sn θ e - ∑ e, D.offX (gs2 fs sn e) (gW D o fs sn θ e) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => (W_off hD hG.ne θ e).symm]
  simp only [smul_add, smul_sub]; abel
include hG in
omit [DecidableEq I] in
lemma card_I : (Fintype.card I : ℝ) ≤ 4 * Fintype.card S := by
  classical
  have a := Edg_c hG Finset.univ
  have b : Edg fs sn (Finset.univ : Finset S) = Finset.univ := by
    ext e; simp only [Finset.mem_univ, iff_true]; exact Finset.mem_biUnion.mpr ⟨fs e, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [gs2]⟩⟩
  rw [b, Finset.card_univ, Finset.card_univ] at a; rw [mul_comm]; exact_mod_cast a
include hD ho hG b0 hθ hβ e0 e1 h1 h2
omit [DecidableEq I] in
/-- bounds of the remainders on local operators -/
lemma rem_bd : (∀ (Y : Finset S) (k : Bool) (A : MM), Al o Y k A → T3 ((2 * (ε * k1 D)^2 * 2^Y.card + 4 * (ε^2 * k2 D) * 4^Y.card) * opN A) (4*β) (RH (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) A) (RH (a1T D o fs sn ε (-θ)) (a2T D o fs sn ε (-θ)) A) (RH (a1T D o fs sn ε zz) (a2T D o fs sn ε zz) A)) ∧
    ∀ (Y : Finset S) (k : Bool) (A : MM), Al o Y k A → T3 ((2 * (ε * k1 D) * 2^Y.card + 4 * (ε^2 * k2 D) * 4^Y.card) * opN A) (4*β) (RW (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) A) (RW (a1T D o fs sn ε (-θ)) (a2T D o fs sn ε (-θ)) A) (RW (a1T D o fs sn ε zz) (a2T D o fs sn ε zz) A) := by
  classical
  have an := aT_nn D.r; have sn' := aS_nn D
  have l1 := ((lt1 hD ho hG hθ hβ).dm (by positivity) (show 2*β ≤ 4*β by linarith)).scale (-(ε:ℂ))
  have l2 := (lt2 hD ho hG hθ hβ).scale (-((ε^2:ℝ):ℂ))
  have s1 : ∀ θ : I → ℝ, ∑ e, (-(ε:ℂ)) • gS1e D o fs sn θ e = a1T D o fs sn ε θ := fun θ => by rw [← Finset.smul_sum, neg_smul]; rfl
  have s2 : ∀ θ : I → ℝ, ∑ p, (-((ε^2:ℝ):ℂ)) • s2T D o fs sn θ p = a2T D o fs sn ε θ := fun θ => by rw [← Finset.smul_sum, neg_smul, ← gS2_sum]; rfl
  have n1 : ‖(-(ε:ℂ))‖ = ε := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg e0.le]
  have n2 : ‖(-((ε^2:ℝ):ℂ))‖ = ε^2 := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [n1] at l1; rw [n2] at l2
  have d4 : 0 ≤ 4*β := by positivity
  have kn : 0 ≤ k2 D := by unfold k2; positivity
  have h2' : ε^2 * k2 D ≤ 1/2 := by nlinarith [mul_nonneg e0.le kn]
  have t0 := Ty_id (o := o) d4
  have c1 : 16 * (ε * (112 * aT D.r)) * (4:ℕ) * (2:ℕ) * (1:ℝ)^2 ≤ ε * k1 D := by unfold k1; push_cast; nlinarith [mul_nonneg e0.le an]
  have c1' : 16 * (ε * (112 * aT D.r)) * (4:ℕ) * (2:ℕ) * (2*1:ℝ)^2 ≤ ε * k1 D := by unfold k1; push_cast; nlinarith [mul_nonneg e0.le an]
  have c2 : 16 * (ε^2 * aS D) * (64:ℕ) * (4:ℕ) * (1:ℝ)^4 ≤ ε^2 * k2 D := by unfold k2; push_cast; nlinarith
  have u2 := dr_type ho l1 t0 zero_le_one le_rfl (by positivity) d4 c1 h1 2
  have u1 := dr_type ho l1 t0 zero_le_one le_rfl (by positivity) d4 c1 h1 1
  have w1 := dr_type ho l2 t0 zero_le_one le_rfl (by positivity) d4 c2 h2' 1
  have w0 := dr_type ho l1 w1 (by positivity) (by norm_num) (by positivity) d4 c1' h1 0
  simp only [s1, s2] at u2 u1 w1 w0
  constructor <;> intro Y k A hA
  · have := (u2 Y k A hA).add (w0 Y k A hA)
    exact this.mono d4 (le_of_eq (by norm_num; ring)) le_rfl
  · have := (u1 Y k A hA).add (w0 Y k A hA)
    exact this.mono d4 (le_of_eq (by norm_num; ring)) le_rfl
/-- **the second difference of `Ĥ` in the tilt** -/
theorem gH_d2 : ∃ R : MM, opN R ≤ cRe D * β^2 * Fintype.card S ∧
    dd (gH D o fs sn θ ε) (gH D o fs sn (-θ) ε) (gH D o fs sn zz ε) = (((D.aStar * ε)⁻¹ : ℝ) : ℂ) • ∑ e, QWQ D fs sn e (dd (gW D o fs sn θ e) (gW D o fs sn (-θ) e) (gW D o fs sn zz e)) + ((D.aStar⁻¹ : ℝ) : ℂ) • R := by
  obtain ⟨rh, rw'⟩ := rem_bd hD ho hG b0 hθ hβ e0 e1 h1 h2
  have an := aT_nn D.r; have sn' := aS_nn D
  have kn1 : 0 ≤ k1 D := by unfold k1; positivity
  have kn2 : 0 ≤ k2 D := by unfold k2; positivity
  have hn := opN_nonneg (hl D)
  set rH := fun θ : I → ℝ => RH (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) with hrH
  set rW := fun θ : I → ℝ => RW (a1T D o fs sn ε θ) (a2T D o fs sn ε θ) with hrW
  have H1 : ∀ x : S, T3 (ε^2 * (opN (hl D) * (4 * k1 D ^ 2 + 16 * k2 D))) (6*β) (rH θ (D.hx o x)) (rH (-θ) (D.hx o x)) (rH zz (D.hx o x)) := fun x => by
    refine (rh {x} false _ (Al.hx x (Finset.mem_singleton_self x))).mono (by positivity) ?_ (by linarith)
    have : opN (D.hx o x) ≤ opN (hl D) := by rw [hx_emb]; exact opN_emb x _
    rw [Finset.card_singleton]
    calc _ = (ε^2 * (4 * k1 D ^ 2 + 16 * k2 D)) * opN (D.hx o x) := by ring
      _ ≤ (ε^2 * (4 * k1 D ^ 2 + 16 * k2 D)) * opN (hl D) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have H2 : ∀ e : I, T3 (ε * ((8 * k1 D + 64 * k2 D) * aT D.r)) (6*β) (rW θ (gW D o fs sn θ e)) (rW (-θ) (gW D o fs sn (-θ) e)) (rW zz (gW D o fs sn zz e)) := fun e => by
    have V : ∀ A : MM, Al o (gs2 fs sn e) false A → T3 (ε * (8 * k1 D + 64 * k2 D) * opN A) (4*β) (rW θ A) (rW (-θ) A) (rW zz A) := fun A hA => by
      refine (rw' _ _ A hA).mono (by positivity) (mul_le_mul_of_nonneg_right ?_ (opN_nonneg A)) le_rfl
      have p1 : (2:ℝ)^(gs2 fs sn e).card ≤ 2^2 := pow_le_pow_right₀ (by norm_num) (g2c e)
      have p2 : (4:ℝ)^(gs2 fs sn e).card ≤ 4^2 := pow_le_pow_right₀ (by norm_num) (g2c e)
      have e2 : ε^2 ≤ ε := by nlinarith
      calc _ ≤ 2 * (ε * k1 D) * 2^2 + 4 * (ε * k2 D) * 4^2 := by gcongr
        _ = _ := by ring
    have := T3.app (A := gW D o fs sn θ e) (B := gW D o fs sn (-θ) e) (Z := gW D o fs sn zz e) (b := aT D.r) (δ := 2*β) (F1 := rW θ) (F2 := rW (-θ)) (F0 := rW zz) (K := ε * (8 * k1 D + 64 * k2 D)) (κ := 4*β) (fun A => Al o (gs2 fs sn e) false A) V (by positivity) (by positivity) (gW3 ho hθ hβ e) (gW_al θ e) (gW_al (-θ) e) (gW_al zz e) (fun _ _ => Al.sub) fun _ _ => Al.add
    exact this.mono (by positivity) (le_of_eq (by ring)) (by linarith)
  have T := (T3.sum Finset.univ fun x _ => H1 x).add ((T3.sum Finset.univ fun e _ => H2 e).smul (ε:ℂ))
  have bd := T.d2
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, Complex.norm_real, Real.norm_of_nonneg e0.le] at bd
  have ci := card_I hG
  set R0 : MM := (∑ x, rH θ (D.hx o x) + (ε:ℂ) • ∑ e, rW θ (gW D o fs sn θ e)) + (∑ x, rH (-θ) (D.hx o x) + (ε:ℂ) • ∑ e, rW (-θ) (gW D o fs sn (-θ) e)) - (∑ x, rH zz (D.hx o x) + (ε:ℂ) • ∑ e, rW zz (gW D o fs sn zz e)) - (∑ x, rH zz (D.hx o x) + (ε:ℂ) • ∑ e, rW zz (gW D o fs sn zz e)) with hR0
  refine ⟨((ε^2:ℝ)⁻¹ : ℂ) • R0, ?_, ?_⟩
  · refine (opN_smul' _ _).trans ?_
    rw [show ‖((ε^2:ℝ)⁻¹ : ℂ)‖ = (ε^2)⁻¹ by rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    refine (mul_le_mul_of_nonneg_left bd (by positivity)).trans ?_
    have c0 : 0 ≤ (8 * k1 D + 64 * k2 D) * aT D.r := by positivity
    calc _ = 36 * β^2 * (Fintype.card S * (opN (hl D) * (4 * k1 D ^ 2 + 16 * k2 D)) + Fintype.card I * ((8 * k1 D + 64 * k2 D) * aT D.r)) := by field_simp; ring
      _ ≤ 36 * β^2 * (Fintype.card S * (opN (hl D) * (4 * k1 D ^ 2 + 16 * k2 D)) + (4 * Fintype.card S) * ((8 * k1 D + 64 * k2 D) * aT D.r)) := by gcongr
      _ = _ := by unfold cRe; ring
  · have q : ∀ e, QWQ D fs sn e (dd (gW D o fs sn θ e) (gW D o fs sn (-θ) e) (gW D o fs sn zz e)) = QWQ D fs sn e (gW D o fs sn θ e) + QWQ D fs sn e (gW D o fs sn (-θ) e) - QWQ D fs sn e (gW D o fs sn zz e) - QWQ D fs sn e (gW D o fs sn zz e) := fun e => by unfold QWQ dd; noncomm_ring
    have ap := aStar_pos hD
    rw [Finset.sum_congr rfl fun e _ => q e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    unfold dd; rw [gH_exp hD ho hG θ, gH_exp hD ho hG (-θ), gH_exp hD ho hG zz]
    have r1 : (((D.aStar * ε)⁻¹ : ℝ) : ℂ) = (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) * (ε:ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp
    have r2 : ((D.aStar⁻¹ : ℝ) : ℂ) * ((ε^2:ℝ)⁻¹ : ℂ) = (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1; rw [mul_inv]
    rw [smul_smul, r2, r1, ← smul_smul, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub, hR0]; congr 1
    simp only [smul_add, smul_sub]; abel
end L
end FH.HX.U
#print axioms FH.HX.U.gH_d2
