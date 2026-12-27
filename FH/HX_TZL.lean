/-
FH.HX_TZL: the dressed pins `U† ∑(b_x + b_x†) U` on a finite graph of degree at most 4: bounded commutators with local operators (`dr_loc`), and a bounded change for
each removed edge (`dr_diff`). Used for Lemma G.1.
-/
import FH.HX_TZK

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section flip
variable {n : Type} [Fintype n] [DecidableEq n]
lemma Et_neg {S : Matrix n n ℂ} (h : Skew S) (t : ℝ) : Et (-S) t = (Et S t)ᴴ := by
  rw [Et_star h]; unfold Et; congr 1; rw [smul_neg]; push_cast; rw [neg_smul]
lemma Sk_neg {S : Matrix n n ℂ} (h : Skew S) : Skew (-S) := by unfold Skew at h ⊢; rw [conjTranspose_neg, h]
lemma br_flip {S : Matrix n n ℂ} (h : Skew S) (F A : Matrix n n ℂ) (t : ℝ) : opN (brk (cj (Et (-S) t) F) A) ≤ opN (brk F (cj (Et S t) A)) := by
  have u := Et_unit h t
  have e : brk (cj (Et (-S) t) F) A = cj (Et (-S) t) (brk F (cj (Et S t) A)) := by
    have u' := Et_unit (Sk_neg h) t
    have : cj (Et (-S) t) (cj (Et S t) A) = A := by
      rw [Et_neg h]; unfold cj; rw [conjTranspose_conjTranspose]
      calc _ = ((Et S t)ᴴ * Et S t) * A * ((Et S t)ᴴ * Et S t) := by simp only [mul_assoc]
        _ = A := by rw [u.2, one_mul, mul_one]
    unfold brk; rw [cj_sub, cj_mul u'.2, cj_mul u'.2, this]
  rw [e]; exact opN_unit (Et_unit (Sk_neg h) t).1 (Et_unit (Sk_neg h) t).2 _
lemma brk_sm {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) : brk (∑ i ∈ s, A i) B = ∑ i ∈ s, brk (A i) B := by unfold brk; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
lemma brk_z {A B : Matrix n n ℂ} (h : A * B = B * A) : brk A B = 0 := by unfold brk; rw [h, sub_self]
end flip

/-- a graph of degree at most 4 without loops -/
structure Gr4 {S : Type} [Fintype S] [DecidableEq S] {I : Type} [Fintype I] (fs sn : I → S) : Prop where
  deg : ∀ x, (Finset.univ.filter fun e => x ∈ gs2 fs sn e).card ≤ 4
  ne : ∀ e, fs e ≠ sn e

section L
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn)
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
/-! ### counting -/
def Edg (fs sn : I → S) (X : Finset S) : Finset I := X.biUnion fun x => Finset.univ.filter fun e => x ∈ gs2 fs sn e
include hG in
lemma Edg_c (X : Finset S) : (Edg fs sn X).card ≤ X.card * 4 := Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hG.deg x
lemma Edg_dj {X : Finset S} {e : I} (h : e ∉ Edg fs sn X) : Disjoint (gs2 fs sn e) X := by
  rw [Finset.disjoint_left]; intro y h1 h2; exact h (Finset.mem_biUnion.mpr ⟨y, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
/-- pairs that meet each other and one of which is in `J` -/
def Prs (fs sn : I → S) (J : Finset I) : Finset (I × I) := J.biUnion fun e => ((Edg fs sn (gs2 fs sn e)).image fun e' => (e, e')) ∪ ((Edg fs sn (gs2 fs sn e)).image fun e' => (e', e))
lemma g2c (e : I) : (gs2 fs sn e).card ≤ 2 := Finset.card_le_two
include hG in
lemma Prs_c (J : Finset I) : (Prs fs sn J).card ≤ J.card * 16 := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_
  have a := Edg_c hG (gs2 fs sn e); have b := g2c (fs := fs) (sn := sn) e
  have := Finset.card_union_le ((Edg fs sn (gs2 fs sn e)).image fun e' => (e, e')) ((Edg fs sn (gs2 fs sn e)).image fun e' => (e', e))
  have c := Finset.card_image_le (s := Edg fs sn (gs2 fs sn e)) (f := fun e' => (e, e')); have d := Finset.card_image_le (s := Edg fs sn (gs2 fs sn e)) (f := fun e' => (e', e))
  omega
lemma s2_out {J : Finset I} {p : I × I} (h : p.1 ∈ J ∨ p.2 ∈ J) (hp : p ∉ Prs fs sn J) : s2G D o fs sn p.1 p.2 = 0 := by
  unfold s2G; rw [if_neg]; rintro ⟨y, hy⟩; rw [Finset.mem_inter] at hy
  apply hp; unfold Prs; rw [Finset.mem_biUnion]
  rcases h with h | h
  · exact ⟨_, h, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_biUnion.mpr ⟨y, hy.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩, rfl⟩)⟩
  · exact ⟨_, h, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_biUnion.mpr ⟨y, hy.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩⟩, rfl⟩)⟩
/-! ### the letters -/
lemma gW_Al (e : I) : Al o (gs2 fs sn e) false (gW D o fs sn z0 e) := by rw [gW0]; exact .Wop (by simp [gs2]) (by simp [gs2]) _
include ho in
lemma gW_le (e : I) : opN (gW D o fs sn z0 e) ≤ wc' D := by rw [gW0]; exact Wop_le ho _ _ _
lemma gW_h (e : I) : Herm (gW D o fs sn z0 e) := by rw [gW0]; exact Wop_herm _ _ _ _
include hD
lemma gS1e_Al (e : I) : Al o (gs2 fs sn e) false (gS1e D o fs sn z0 e) := .SX hD (gW_Al e)
lemma gB_Al (e : I) : Al o (gs2 fs sn e) false (gB D o fs sn z0 e) := .sub (gW_Al e) (.smul _ (.offX hD (gW_Al e)))
lemma s2_Al (p : I × I) : Al o (gs2 fs sn p.1 ∪ gs2 fs sn p.2) false (s2G D o fs sn p.1 p.2) := by
  unfold s2G; split_ifs
  · have a := (gS1e_Al hD (o := o) p.1).mono (Finset.subset_union_left (s₁ := gs2 fs sn p.1) (s₂ := gs2 fs sn p.2))
    have b := (gB_Al hD (o := o) p.2).mono (Finset.subset_union_right (s₁ := gs2 fs sn p.1) (s₂ := gs2 fs sn p.2))
    exact .SX hD (.sub (.mul' a b) (.mul' b a))
  · exact .zero
def σ1 (D : Local) : ℝ := 112 * wc' D
def σ2 (D : Local) : ℝ := 112 * aB D
omit hD in
lemma σ1n : 0 ≤ σ1 D := by have := wc_nn D; unfold σ1; positivity
omit hD in
lemma σ2n : 0 ≤ σ2 D := by have := aB_nn D; unfold σ2; positivity
include ho
lemma gS1e_le (e : I) : opN (gS1e D o fs sn z0 e) ≤ σ1 D := (SX_le hD _ _).trans (by unfold σ1; have := gW_le (D := D) ho (fs := fs) (sn := sn) e; linarith)
lemma s2_le (e e' : I) : opN (s2G D o fs sn e e') ≤ σ2 D := by
  unfold s2G; split_ifs
  · refine (SX_le hD _ _).trans ?_
    have w := wc_nn D
    have b : opN (gB D o fs sn z0 e') ≤ 2 * wc' D := by
      unfold gB; refine (opN_sub _ _).trans ?_
      have a1 := gW_le (D := D) ho (fs := fs) (sn := sn) e'
      have a2 := offX_le hD (X := gs2 fs sn e') (gW D o fs sn z0 e')
      have a3 := opN_smul' (1/2:ℂ) (D.offX (gs2 fs sn e') (gW D o fs sn z0 e'))
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num] at a3; linarith
    have := brk_le' (gS1e D o fs sn z0 e) (gB D o fs sn z0 e')
    have m := mul_le_mul (gS1e_le hD ho (fs := fs) (sn := sn) e) b (opN_nonneg _) σ1n
    have : opN (gA2 D o fs sn z0 e e') ≤ aB D := by
      show opN (brk _ _) ≤ _; unfold aB; unfold σ1 at m; nlinarith
    unfold σ2; linarith
  · rw [opN_zero']; exact σ2n
omit ho in
lemma qqg_le (x : S) : opN (qq x : MM) ≤ 3 := by
  refine opN_le (by norm_num) fun v => ?_
  have hd : (qq x : MM) = diagonal fun s : S → Loc => ((((nup (s x) : ℝ) + ndn (s x)) / 2 - 1 : ℝ) : ℂ) := by
    unfold qq; ext s t; rw [emb_entry]
    by_cases h : s = t
    · subst h; rw [if_pos fun _ _ => rfl, diagonal_apply_eq, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ h]; split_ifs with h1
      · rw [diagonal_apply_ne]; intro h2; apply h; funext u
        by_cases hu : u = x
        · rw [hu, h2]
        · exact h1 u hu
      · rfl
  have b : ∀ t : Loc, |((nup t : ℝ) + ndn t) / 2 - 1| ≤ 3 := fun t => by
    have a1 : nup t ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
    have a2 : ndn t ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
    have a1' : (nup t : ℝ) ≤ 4 := by exact_mod_cast a1
    have a2' : (ndn t : ℝ) ≤ 4 := by exact_mod_cast a2
    have a3 : (0:ℝ) ≤ nup t := Nat.cast_nonneg _; have a4 : (0:ℝ) ≤ ndn t := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have h2 : ‖act (qq x : MM) v‖^2 ≤ (3 * ‖v‖)^2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have e : act (qq x : MM) v s = ((((nup (s x) : ℝ) + ndn (s x)) / 2 - 1 : ℝ) : ℂ) * v s := by
      rw [hd, act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (b _) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
/-- `φ_e` -/
def phg (D : Local) (fs sn : I → S) (e : I) : MM := (D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (fs e) + qq (sn e))
def cphg (D : Local) : ℝ := |D.v0| + 6 * |D.f|
omit hD ho in
lemma cphgn : 0 ≤ cphg D := by unfold cphg; positivity
omit ho in
lemma phg_le (e : I) : opN (phg D fs sn e) ≤ cphg D := by
  unfold phg cphg
  have a := opN_smul' (D.v0:ℂ) (1 : MM); have b := opN_smul' (D.f:ℂ) (qq (fs e) + qq (sn e) : MM)
  have c := opN_add (qq (fs e)) (qq (sn e) : MM); have d := qqg_le hD (fs e); have d' := qqg_le hD (sn e)
  rw [Complex.norm_real, Real.norm_eq_abs] at a b
  have a' := mul_le_mul_of_nonneg_left (opN_one (n := S → Loc)) (abs_nonneg D.v0)
  have b' := mul_le_mul_of_nonneg_left (show opN (qq (fs e) + qq (sn e) : MM) ≤ 6 by linarith) (abs_nonneg D.f)
  exact (opN_add _ _).trans (by linarith)
/-- pins and the subtraction `Φ/a_*` over the edges in `K`: the terms of the generator that are not conjugated -/
def PK (D : Local) (fs sn : I → S) (γ : ℝ) (K : Finset I) : MM := (γ:ℂ) • pins D + ((D.aStar⁻¹ : ℝ):ℂ) • ∑ e ∈ K, phg D fs sn e
def cP (D : Local) : ℝ := 4 + 8 * (D.aStar⁻¹ * cphg D)
omit ho in
lemma cPn : 0 ≤ cP D := by have := cphgn (D := D); have := aStar_pos hD; unfold cP; positivity
lemma pins_br {k : Bool} {X : Finset S} {A : MM} (hA : Al o X k A) : opN (brk (pins D) A) ≤ X.card * (4 * opN A) := by
  have bA : ∀ x : S, Al o {x} false (D.bF x + (D.bF x)ᴴ) := fun x => by
    have : Al o {x} false (D.bF x) := .emb (ev_kb hD false true) (Finset.mem_singleton_self x)
    exact .add this this.star
  have e : brk (pins D) A = ∑ x ∈ X, brk (D.bF x + (D.bF x)ᴴ) A := by
    unfold pins; rw [brk_sm]; symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    exact brk_z ((bA x).comm ho (Finset.disjoint_singleton_left.mpr hx) hA)
  rw [e]; refine (opN_sum _ _).trans ?_
  have : ∀ x ∈ X, opN (brk (D.bF x + (D.bF x)ᴴ) A) ≤ 4 * opN A := fun x _ => by
    have a := brk_le' (D.bF x + (D.bF x)ᴴ) A
    have b := opN_add (D.bF x) (D.bF x)ᴴ; have c := bF_opN hD x; have d := opN_star_le (D.bF x)
    have := mul_le_mul_of_nonneg_right (show opN (D.bF x + (D.bF x)ᴴ) ≤ 2 by linarith) (opN_nonneg A); linarith
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_); rw [Finset.sum_const, nsmul_eq_mul]
include hG in
lemma PK_br {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (K : Finset I) {k : Bool} {X : Finset S} {A : MM} (hA : Al o X k A) : opN (brk (PK D fs sn γ K) A) ≤ X.card * (cP D * opN A) := by
  have a0 := aStar_pos hD; have ai : 0 ≤ D.aStar⁻¹ := by positivity
  have c0 := cphgn (D := D); have n0 := opN_nonneg A
  have pA : ∀ e, Al o (gs2 fs sn e) false (phg D fs sn e) := fun e => by
    unfold phg qq; exact .add (.smul _ .one) (.smul _ (.add (.emb (ev_diag _) (by simp [gs2])) (.emb (ev_diag _) (by simp [gs2]))))
  have e : brk (∑ e ∈ K, phg D fs sn e) A = ∑ e ∈ K.filter (· ∈ Edg fs sn X), brk (phg D fs sn e) A := by
    rw [brk_sm]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hn => ?_
    exact brk_z ((pA e).comm ho (Edg_dj fun k => hn (Finset.mem_filter.mpr ⟨he, k⟩)) hA)
  have b1 : opN (brk (∑ e ∈ K, phg D fs sn e) A) ≤ X.card * 4 * (2 * (cphg D * opN A)) := by
    rw [e]; refine (opN_sum _ _).trans ?_
    have t := Finset.sum_le_card_nsmul (K.filter (· ∈ Edg fs sn X)) (fun e => opN (brk (phg D fs sn e) A)) (2 * (cphg D * opN A)) fun e _ => (brk_le' _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phg_le hD e) n0) two_pos.le)
    refine t.trans ?_; rw [nsmul_eq_mul]
    have cd : (K.filter (· ∈ Edg fs sn X)).card ≤ X.card * 4 := (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2).trans (Edg_c hG X)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (by positivity)
  have e2 : brk (PK D fs sn γ K) A = (γ:ℂ) • brk (pins D) A + ((D.aStar⁻¹ : ℝ):ℂ) • brk (∑ e ∈ K, phg D fs sn e) A := by
    unfold PK brk; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  rw [e2]; refine (opN_add _ _).trans ?_
  have t1 := opN_smul' (γ:ℂ) (brk (pins D) A); have t2 := opN_smul' ((D.aStar⁻¹ : ℝ):ℂ) (brk (∑ e ∈ K, phg D fs sn e) A)
  rw [Complex.norm_real, Real.norm_of_nonneg g0] at t1; rw [Complex.norm_real, Real.norm_of_nonneg ai] at t2
  have t3 := (mul_le_of_le_one_left (opN_nonneg _) g1).trans (pins_br hD ho hA)
  have t4 := mul_le_mul_of_nonneg_left b1 ai
  unfold cP
  calc _ ≤ X.card * (4 * opN A) + D.aStar⁻¹ * (X.card * 4 * (2 * (cphg D * opN A))) := by linarith
    _ = _ := by ring
omit hD ho
/-! ### sums over the edges in `K` -/
def S1K (D : Local) (o : S → ℕ) (fs sn : I → S) (K : Finset I) : MM := ∑ e ∈ K, gS1e D o fs sn z0 e
def S2K (D : Local) (o : S → ℕ) (fs sn : I → S) (K : Finset I) : MM := ∑ p ∈ K ×ˢ K, s2G D o fs sn p.1 p.2
lemma sk1e (e : I) : Skew (gS1e D o fs sn z0 e) := SX_skew D _ _ (gW_h e)
lemma sk2e (e e' : I) : Skew (s2G D o fs sn e e') := by
  unfold s2G; split_ifs
  · refine SX_skew D _ _ ?_; unfold Herm; rw [gA2_star]; congr 1; funext e; simp
  · unfold Skew; simp
lemma skK1 (K : Finset I) : Skew (S1K D o fs sn K) := Skew.sum _ fun e => sk1e e
lemma skK2 (K : Finset I) : Skew (S2K D o fs sn K) := Skew.sum _ fun p => sk2e _ _
/-- `e^{-ε²S₂}(pins)e^{ε²S₂}` -/
def FK (D : Local) (o : S → ℕ) (fs sn : I → S) (γ ε : ℝ) (K : Finset I) : MM := cj (Et (-S2K D o fs sn K) (ε^2)) (PK D fs sn γ K)
/-- the dressed pins -/
def DK (D : Local) (o : S → ℕ) (fs sn : I → S) (γ ε : ℝ) (K : Finset I) : MM := cj (Et (-S1K D o fs sn K) ε) (FK D o fs sn γ ε K)
/-- constants -/
def cc2D (D : Local) : ℝ := 2 * (4 * cP D + 4 * 256 * (4 * cP D * σ2 D))
def cc3D (D : Local) : ℝ := 2 * (cc2D D + 4 * 16 * (cc2D D * σ1 D))
include hD in
lemma cc2n : 0 ≤ cc2D D := by have := σ2n (D := D); have := cPn hD; unfold cc2D; positivity
include hD in
lemma cc3n : 0 ≤ cc3D D := by have := σ1n (D := D); have := cc2n hD; unfold cc3D; positivity
/-- `ε` is small -/
structure Sml (D : Local) (ε : ℝ) : Prop where
  p : 0 ≤ ε
  l : ε ≤ 1
  a : 8 * (256:ℕ) * σ2 D * ε^2 ≤ 1
  b : 8 * (16:ℕ) * σ1 D * ε ≤ 1
variable {ε : ℝ} (hε : Sml D ε) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1)
include hD ho hG hε g0 g1
lemma fam2 (K : Finset I) : Fam (K ×ˢ K) (fun p : I × I => s2G D o fs sn p.1 p.2) (PK D fs sn γ K) 256 (σ2 D) (4 * cP D * σ2 D) (ε^2) where
  sk := skK2 K
  σ0 := σ2n
  φ0 := by have := σ2n (D := D); have := cPn hD; positivity
  T0 := sq_nonneg _
  le p _ := s2_le hD ho _ _
  nb p _ := by
    set X := gs2 fs sn p.1 ∪ gs2 fs sn p.2
    have hX : X.card ≤ 4 := (Finset.card_union_le _ _).trans (by have := g2c (fs := fs) (sn := sn) p.1; have := g2c (fs := fs) (sn := sn) p.2; omega)
    refine ⟨Prs fs sn (Edg fs sn X), (Prs_c hG _).trans (by have := Edg_c hG X; omega), fun q _ hq => ?_⟩
    by_cases k : q.1 ∈ Edg fs sn X ∨ q.2 ∈ Edg fs sn X
    · rw [s2_out k hq]; unfold brk; simp
    · push_neg at k
      exact brk_z ((s2_Al hD q).comm ho (Finset.disjoint_union_left.mpr ⟨Edg_dj k.1, Edg_dj k.2⟩) (s2_Al hD p))
  br p _ := by
    have hX : (gs2 fs sn p.1 ∪ gs2 fs sn p.2).card ≤ 4 := (Finset.card_union_le _ _).trans (by have := g2c (fs := fs) (sn := sn) p.1; have := g2c (fs := fs) (sn := sn) p.2; omega)
    have cp := cPn hD
    have a := PK_br hD ho hG g0 g1 K (s2_Al hD (o := o) (fs := fs) (sn := sn) p)
    have b := s2_le hD ho (fs := fs) (sn := sn) p.1 p.2
    have c : (((gs2 fs sn p.1 ∪ gs2 fs sn p.2).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hX
    refine a.trans ?_
    calc _ ≤ 4 * (cP D * opN (s2G D o fs sn p.1 p.2)) := mul_le_mul_of_nonneg_right c (by have := opN_nonneg (s2G D o fs sn p.1 p.2); positivity)
      _ ≤ 4 * (cP D * σ2 D) := by have := mul_le_mul_of_nonneg_left b cp; linarith
      _ = _ := by ring
  sm := hε.a
/-- first dressing: local commutators -/
lemma FK_loc (K : Finset I) {k : Bool} {X : Finset S} (hX : X.card ≤ 4) {A : MM} (hA : Al o X k A) {a : ℝ} (ha : opN A ≤ a) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ ε^2) :
    opN (brk (cj (Et (-S2K D o fs sn K) x) (PK D fs sn γ K)) A) ≤ cc2D D * a := by
  have a0 := (opN_nonneg _).trans ha
  refine (br_flip (skK2 K) _ _ _).trans ?_
  have := lr (fam2 hD ho hG hε g0 g1 K) (by nlinarith [hε.p, hε.l]) (A := A) (N := Prs fs sn (Edg fs sn X)) ((Prs_c hG _).trans (by have := Edg_c hG X; omega)) (fun q _ hq => by
    by_cases k : q.1 ∈ Edg fs sn X ∨ q.2 ∈ Edg fs sn X
    · rw [s2_out k hq]; unfold brk; simp
    · push_neg at k
      exact brk_z ((s2_Al hD q).comm ho (Finset.disjoint_union_left.mpr ⟨Edg_dj k.1, Edg_dj k.2⟩) hA)) ha (φ' := 4 * cP D * a) (by
    have c : ((X.card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hX
    have cp := cPn hD
    refine (PK_br hD ho hG g0 g1 K hA).trans ?_
    calc _ ≤ 4 * (cP D * opN A) := mul_le_mul_of_nonneg_right c (by have := opN_nonneg A; positivity)
      _ ≤ 4 * (cP D * a) := by have := mul_le_mul_of_nonneg_left ha cp; linarith
      _ = _ := by ring) x x0 x1
  refine this.trans (le_of_eq ?_); unfold cc2D; push_cast; ring
lemma fam1 (K : Finset I) : Fam K (fun e => gS1e D o fs sn z0 e) (FK D o fs sn γ ε K) 16 (σ1 D) (cc2D D * σ1 D) ε where
  sk := skK1 K
  σ0 := σ1n
  φ0 := mul_nonneg (cc2n hD) σ1n
  T0 := hε.p
  le e _ := gS1e_le hD ho e
  nb e _ := ⟨Edg fs sn (gs2 fs sn e), (Edg_c hG _).trans (by have := g2c (fs := fs) (sn := sn) e; omega), fun q _ hq => brk_z ((gS1e_Al hD q).comm ho (Edg_dj hq) (gS1e_Al hD e))⟩
  br e _ := FK_loc hD ho hG hε g0 g1 K ((g2c e).trans (by norm_num)) (gS1e_Al hD e) (gS1e_le hD ho e) (sq_nonneg _) le_rfl
  sm := hε.b
/-- **the dressed pins have bounded commutators with local operators** -/
theorem DK_loc (K : Finset I) {k : Bool} {X : Finset S} (hX : X.card ≤ 4) {A : MM} (hA : Al o X k A) {a : ℝ} (ha : opN A ≤ a) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ ε) :
    opN (brk (cj (Et (-S1K D o fs sn K) x) (FK D o fs sn γ ε K)) A) ≤ cc3D D * a := by
  refine (br_flip (skK1 K) _ _ _).trans ?_
  have := lr (fam1 hD ho hG hε g0 g1 K) hε.l (A := A) (N := Edg fs sn X) ((Edg_c hG _).trans (by omega)) (fun q _ hq => brk_z ((gS1e_Al hD q).comm ho (Edg_dj hq) hA)) ha
    (FK_loc hD ho hG hε g0 g1 K hX hA ha (sq_nonneg _) le_rfl) x x0 x1
  refine this.trans (le_of_eq ?_); unfold cc3D; push_cast; ring
def cc4D (D : Local) : ℝ := cc3D D * σ1 D + 16 * (cc2D D * σ2 D) + D.aStar⁻¹ * cphg D
omit ho hG hε g0 g1 in
lemma cc4n : 0 ≤ cc4D D := by have := σ1n (D := D); have := σ2n (D := D); have := cc2n hD; have := cc3n hD; have := cphgn (D := D); have := aStar_pos hD; unfold cc4D; positivity
/-- **removing edges changes the dressed pins by a constant for each edge** -/
theorem DK_diff {J K : Finset I} (hJ : J ⊆ K) : opN (DK D o fs sn γ ε K - DK D o fs sn γ ε J) ≤ cc4D D * (K \ J).card := by
  have e0 := hε.p; have e1 := hε.l; have e2 : ε^2 ≤ 1 := by nlinarith
  have s1 := σ1n (D := D); have s2 := σ2n (D := D); have n2 := cc2n hD; have n3 := cc3n hD; have cp := cphgn (D := D); have a0 := aStar_pos hD
  have brl : ∀ (A B : MM), brk A B = -brk B A := fun A B => by unfold brk; abel
  have oneg : ∀ A : MM, opN (-A) ≤ opN A := opN_neg
  -- first rotation
  have a1 := duhG (S := -S1K D o fs sn K) (S' := -S1K D o fs sn J) (F := FK D o fs sn γ ε K) (Sk_neg (skK1 K)) (Sk_neg (skK1 J)) (t := ε) (c := (K \ J).card * (cc3D D * σ1 D)) e0 (by positivity) (fun x x0 x1 => by
    have e : -S1K D o fs sn K - -S1K D o fs sn J = -∑ e ∈ K \ J, gS1e D o fs sn z0 e := by
      unfold S1K; rw [← Finset.sum_sdiff hJ]; abel
    rw [e, brl, show ∀ X Y : MM, -brk X (-Y) = brk X Y from fun X Y => by unfold brk; noncomm_ring]
    rw [brl, brk_sm]; refine (oneg _).trans ((opN_sum _ _).trans ?_)
    rw [← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
    rw [brl]; exact (oneg _).trans (DK_loc hD ho hG hε g0 g1 K ((g2c e).trans (by norm_num)) (gS1e_Al hD e) (gS1e_le hD ho e) x0 x1))
  -- second rotation
  have a2 := duhG (S := -S2K D o fs sn K) (S' := -S2K D o fs sn J) (F := PK D fs sn γ K) (Sk_neg (skK2 K)) (Sk_neg (skK2 J)) (t := ε^2) (c := (K \ J).card * 16 * (cc2D D * σ2 D)) (sq_nonneg _) (by positivity) (fun x x0 x1 => by
    have hs : J ×ˢ J ⊆ K ×ˢ K := Finset.product_subset_product hJ hJ
    have e : -S2K D o fs sn K - -S2K D o fs sn J = -∑ p ∈ ((K ×ˢ K) \ (J ×ˢ J)).filter (· ∈ Prs fs sn (K \ J)), s2G D o fs sn p.1 p.2 := by
      have : ∑ p ∈ ((K ×ˢ K) \ (J ×ˢ J)).filter (· ∈ Prs fs sn (K \ J)), s2G D o fs sn p.1 p.2 = ∑ p ∈ (K ×ˢ K) \ (J ×ˢ J), s2G D o fs sn p.1 p.2 := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
        have hq : p ∉ Prs fs sn (K \ J) := fun k => hn (Finset.mem_filter.mpr ⟨hp, k⟩)
        rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product] at hp
        refine s2_out ?_ hq
        by_cases k : p.1 ∈ J
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp.1.2, fun k2 => hp.2 ⟨k, k2⟩⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hp.1.1, k⟩)
      rw [this]; unfold S2K; rw [← Finset.sum_sdiff hs]; abel
    rw [e, brl, show ∀ X Y : MM, -brk X (-Y) = brk X Y from fun X Y => by unfold brk; noncomm_ring]
    rw [brl, brk_sm]; refine (oneg _).trans ((opN_sum _ _).trans ?_)
    have cd : (((K ×ˢ K) \ (J ×ˢ J)).filter (· ∈ Prs fs sn (K \ J))).card ≤ (K \ J).card * 16 := (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2).trans (Prs_c hG _)
    have t := Finset.sum_le_card_nsmul (((K ×ˢ K) \ (J ×ˢ J)).filter (· ∈ Prs fs sn (K \ J))) (fun p => opN (brk (s2G D o fs sn p.1 p.2) (cj (Et (-S2K D o fs sn K) x) (PK D fs sn γ K)))) (cc2D D * σ2 D) (fun p _ => by
      dsimp only; rw [brl]; refine (oneg _).trans (FK_loc hD ho hG hε g0 g1 K ?_ (s2_Al hD p) (s2_le hD ho _ _) x0 x1)
      exact (Finset.card_union_le _ _).trans (by have := g2c (fs := fs) (sn := sn) p.1; have := g2c (fs := fs) (sn := sn) p.2; omega))
    refine t.trans ?_; rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (by positivity))
  have dP : opN (PK D fs sn γ K - PK D fs sn γ J) ≤ D.aStar⁻¹ * cphg D * (K \ J).card := by
    have e : PK D fs sn γ K - PK D fs sn γ J = ((D.aStar⁻¹ : ℝ):ℂ) • ∑ e ∈ K \ J, phg D fs sn e := by
      unfold PK; rw [← Finset.sum_sdiff hJ, smul_add]; abel
    rw [e]; refine (opN_smul' _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]; refine mul_le_mul_of_nonneg_left ((opN_sum _ _).trans ?_) (by positivity)
    rw [mul_comm, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun e _ => phg_le hD e
  have u2 := Et_unit (Sk_neg (skK2 (D := D) (o := o) (fs := fs) (sn := sn) J)) (ε^2)
  have u1 := Et_unit (Sk_neg (skK1 (D := D) (o := o) (fs := fs) (sn := sn) J)) ε
  have e : DK D o fs sn γ ε K - DK D o fs sn γ ε J = (cj (Et (-S1K D o fs sn K) ε) (FK D o fs sn γ ε K) - cj (Et (-S1K D o fs sn J) ε) (FK D o fs sn γ ε K))
      + cj (Et (-S1K D o fs sn J) ε) ((cj (Et (-S2K D o fs sn K) (ε^2)) (PK D fs sn γ K) - cj (Et (-S2K D o fs sn J) (ε^2)) (PK D fs sn γ K)) + cj (Et (-S2K D o fs sn J) (ε^2)) (PK D fs sn γ K - PK D fs sn γ J)) := by
    unfold DK FK; simp only [cj_sub, cj_add]; abel
  rw [e]; refine (opN_add _ _).trans ?_
  have a3 := (opN_unit u1.1 u1.2 ((cj (Et (-S2K D o fs sn K) (ε^2)) (PK D fs sn γ K) - cj (Et (-S2K D o fs sn J) (ε^2)) (PK D fs sn γ K)) + cj (Et (-S2K D o fs sn J) (ε^2)) (PK D fs sn γ K - PK D fs sn γ J))).trans (opN_add _ _)
  have a4 := (opN_unit u2.1 u2.2 (PK D fs sn γ K - PK D fs sn γ J)).trans dP
  have b1 := a1.trans (mul_le_of_le_one_right (by positivity) e1)
  have b2 := a2.trans (mul_le_of_le_one_right (by positivity) e2)
  unfold cc4D; linarith
end L
end FH.HX.Pm
#print axioms FH.HX.Pm.DK_loc
#print axioms FH.HX.Pm.DK_diff
