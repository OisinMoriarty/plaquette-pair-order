/-
FH.HR_Rho (second encoding of Parts H, I):
* `Urot_unit`: `U = e^{ε²S₂}e^{εS₁}` is unitary (S₁, S₂ are skew).
* `rhoT_of_rhoL`: `U ρ_L U†` is the normalised projection onto `𝒢` (I.0; first claim of I_14).  Needs `ε ≠ 0`.
* `rhoL_square`: `ρ_L(D_0†D_{gy}) = ρ_L(D_0†D_y)` (last sentence of Lemma I.14; last claim of I_14).
* `Theorem_0_1_of`: the conclusion of I.16 for good local data gives Theorem 0.1 as stated in FH.A_Model.
-/
import FH.HR_Canon

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

section Sk
variable {n : Type*} [Fintype n] [DecidableEq n]
def Skew (A : Matrix n n ℂ) : Prop := Aᴴ = -A
lemma Skew.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i, Skew (A i)) : Skew (∑ i ∈ s, A i) := by
  unfold Skew; rw [conjTranspose_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => h i
lemma Skew.rsmul {A : Matrix n n ℂ} (h : Skew A) (r : ℝ) : Skew ((r:ℂ) • A) := by
  unfold Skew at *; rw [conjTranspose_smul, h, Complex.star_def, Complex.conj_ofReal, smul_neg]
lemma uexp_unit {A : Matrix n n ℂ} (h : Skew A) : uexp A * (uexp A)ᴴ = 1 := by
  have hH : Herm (-Complex.I • A) := by
    unfold Herm; unfold Skew at h; rw [conjTranspose_smul, h]; simp
  unfold uexp; rw [fcal_star hH, fcal_mul hH, ← fcal_one hH]; congr 1; funext t
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
end Sk

section D
variable (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ)
lemma PX_herm (X : Finset S) : Herm (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  unfold Herm Local.PX; rw [prodEmb_star]; congr 1; funext x
  split_ifs
  · ext a b; simp [kb, conjTranspose_apply, mul_comm]
  · simp
lemma QX_herm (X : Finset S) : Herm (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) := herm_one.sub (PX_herm D X)
lemma hx_herm (x : S) : Herm (D.hx o x) := by
  unfold Local.hx
  refine ((hRaw_herm o x).sub (herm_one.rsmul _)).sub (Herm.rsmul ?_ _)
  unfold Herm; rw [emb_star]; congr 1; rw [diagonal_conjTranspose]; congr 1; funext s; simp
lemma RX_herm (X : Finset S) : Herm (D.RX o X) := by
  have h : Herm (∑ x ∈ X, D.hx o x) := Herm.sum _ fun x => hx_herm D o x
  unfold Local.RX Herm; rw [fcal_star h]; congr 1; funext t; simp
lemma SX_skew (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (hA : Herm A) : Skew (D.SX o X A) := by
  unfold Skew Local.SX
  rw [conjTranspose_sub]; simp only [conjTranspose_mul]
  rw [show Aᴴ = A from hA, show (D.PX X)ᴴ = D.PX X from PX_herm D X, show (D.RX o X)ᴴ = D.RX o X from RX_herm D o X]
  simp only [mul_assoc, neg_sub]
lemma offX_herm (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (hA : Herm A) : Herm (D.offX X A) := by
  unfold Herm Local.offX
  rw [conjTranspose_add]; simp only [conjTranspose_mul]
  rw [show Aᴴ = A from hA, show (D.PX X)ᴴ = D.PX X from PX_herm D X, show (D.QX X)ᴴ = D.QX X from QX_herm D X, add_comm]
  simp only [mul_assoc]
variable (L : ℕ) [NeZero L]
lemma S1e_skew (e : Link L) : Skew (S1e D L e) := SX_skew D _ _ (Wop_herm _ _ _ _)
lemma A2_herm (e e' : Link L) : Herm (A2 D L e e') := by
  have hB : Herm (We D L e' - (1/2:ℂ) • D.offX e'.set (We D L e')) := by
    have : ((1/2:ℂ)) = ((1/2:ℝ):ℂ) := by norm_num
    rw [this]; exact (Wop_herm _ _ _ _).sub ((offX_herm D _ (Wop_herm _ _ _ _)).rsmul _)
  have hS := S1e_skew D L e
  unfold Herm A2; unfold Herm at hB; unfold Skew at hS
  simp only [conjTranspose_sub, conjTranspose_mul] at hB ⊢
  rw [hS, hB]; simp only [mul_neg, neg_mul]; abel
lemma S2_skew : Skew (S2 D L) := by
  unfold S2
  refine Skew.sum _ fun e => Skew.sum _ fun e' => ?_
  split_ifs
  · exact SX_skew D _ _ (A2_herm D L e e')
  · unfold Skew; simp
/-- the rotation is unitary -/
theorem Urot_unit (ε : ℝ) : Urot D L ε * (Urot D L ε)ᴴ = 1 ∧ (Urot D L ε)ᴴ * Urot D L ε = 1 := by
  have h1 := uexp_unit ((S2_skew D L).rsmul (ε^2))
  have h2 := uexp_unit ((Skew.sum Finset.univ (S1e_skew D L)).rsmul ε)
  have : Urot D L ε * (Urot D L ε)ᴴ = 1 := by
    unfold Urot S1
    rw [conjTranspose_mul]
    calc _ = uexp (((ε^2:ℝ):ℂ) • S2 D L) * (uexp ((ε:ℂ) • ∑ e, S1e D L e) * (uexp ((ε:ℂ) • ∑ e, S1e D L e))ᴴ) * (uexp (((ε^2:ℝ):ℂ) • S2 D L))ᴴ := by
          simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one, h1]
  exact ⟨this, mul_eq_one_comm.mp this⟩
end D

section Rho
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
/-- on the sector `Q = N/2` -/
lemma Q_sec {v : Vec (Fock L)} (hv : Sector L v) : act (Qop L) v = ((Nn L / 2 : ℝ):ℂ) • v := by
  ext s
  rw [act_apply, Finset.sum_eq_single s, PiLp.smul_apply, smul_eq_mul]
  · by_cases h : v s = 0
    · simp [h]
    · unfold Qop; rw [diagonal_apply_eq]
      obtain ⟨a, b⟩ := hv s h
      have a' : (cnt nup s : ℝ) = 3 * (L:ℝ)^2 / 2 := by have : (2:ℝ) * cnt nup s = 3 * (L:ℝ)^2 := by exact_mod_cast a
                                                        linarith
      have b' : (cnt ndn s : ℝ) = 3 * (L:ℝ)^2 / 2 := by have : (2:ℝ) * cnt ndn s = 3 * (L:ℝ)^2 := by exact_mod_cast b
                                                        linarith
      unfold qtot Nn; rw [a', b']; congr 2; ring
  · intro b _ hb; unfold Qop; rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- slope and constant of `U H^el U† ↦ H_μ` on the sector -/
def kap (D : Local) (ε : ℝ) : ℝ := (D.aStar * ε^2)⁻¹
def kc (D : Local) (L : ℕ) (ε μ : ℝ) : ℝ :=
  -(kap D ε * (Nn L * D.E2 + 2 * D.muAt * (Nn L / 2) + ε^2 * (2 * Nn L * D.v0 + 4 * D.f * (Nn L / 2)))) - μ * (Nn L / 2)
include hD
/-- `H_μ U v = U (κ H^el + c) v` on the sector -/
lemma Hmu_U (ε μ : ℝ) {v : Vec (Fock L)} (hv : Sector L v) :
    act (Hmu D L ε μ) (act (Urot D L ε) v) = act (Urot D L ε) (((kap D ε : ℝ):ℂ) • act (Hel D L ε) v + ((kc D L ε μ : ℝ):ℂ) • v) := by
  obtain ⟨u1, u2⟩ := Urot_unit D L ε
  have hUv : Sector L (act (Urot D L ε) v) := sec_inv (Urot_cons hD L ε) v hv
  have q1 := Q_sec hv; have q2 := Q_sec hUv
  have e1 : act (Urot D L ε)ᴴ (act (Urot D L ε) v) = v := by rw [← act_mul, u2, act_one]
  have vsub : ∀ a b : Vec (Fock L), act (Urot D L ε) (a - b) = act (Urot D L ε) a - act (Urot D L ε) b := fun a b => map_sub (toEuclideanLin (Urot D L ε)) a b
  have hk : (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) = ((kap D ε : ℝ):ℂ) := rfl
  unfold Hmu Hhat
  rw [hk]
  generalize Urot D L ε = U at *
  simp only [act_sub, act_smul, act_add, act_mul, e1, act_one, q1, q2, vsub, act_vadd, act_vsmul]
  unfold kc
  generalize act U (act (Hel D L ε) v) = z
  generalize act U v = u
  generalize kap D ε = k
  push_cast
  module
lemma kap_pos {ε : ℝ} (hε : ε ≠ 0) : 0 < kap D ε := by
  unfold kap Local.aStar
  have : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
  positivity
/-- **`U ρ_L U†` is `ρ̃`** (I.0) -/
theorem rhoT_of_rhoL (hL : Even L) {ε : ℝ} (hε : ε ≠ 0) (μ : ℝ) {ρ : FOp L} (h : IsRhoL D L ε ρ) :
    IsRhoT D L ε μ (Urot D L ε * ρ * (Urot D L ε)ᴴ) := by
  obtain ⟨u1, u2⟩ := Urot_unit D L ε
  have hc := Urot_cons hD L ε
  have hk := kap_pos hD hε
  set U := Urot D L ε with hU
  obtain ⟨v, v1, v2, v3, v4⟩ := secMin_att hL (Hel_herm D L ε) (Hel_cons L ε)
  set E := secMin L (Hel D L ε) with hE
  have nU : ∀ w, ‖act U w‖ = ‖w‖ := by
    intro w
    have : (inner ℂ (act U w) (act U w) : ℂ) = inner ℂ w w := by rw [inner_act_left, ← act_mul, u2, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖act U w‖^2 = ‖w‖^2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  have back : ∀ w, act U (act Uᴴ w) = w := fun w => by rw [← act_mul, u1, act_one]
  have eig : ∀ w, Sector L w → act (Hel D L ε) w = (E:ℂ) • w → act (Hmu D L ε μ) (act U w) = ((kap D ε * E + kc D L ε μ : ℝ):ℂ) • act U w := by
    intro w hw he; rw [Hmu_U hD ε μ hw, he, smul_smul, ← add_smul, act_vsmul]; push_cast; rfl
  have hmin : secMin L (Hmu D L ε μ) = kap D ε * E + kc D L ε μ := by
    refine secMin_eq (v := act U v) (sec_inv hc v v1) (by rw [nU, v2]) (eig v v1 v3) fun w hw => ?_
    set w' := act Uᴴ w with hw'
    have hs : Sector L w' := sec_inv hc.star w hw
    have h1 := v4 w' hs
    have e2 : ev w (Hmu D L ε μ) = (kap D ε : ℂ) * ev w' (Hel D L ε) + (kc D L ε μ : ℂ) * ((‖w'‖^2 : ℝ):ℂ) := by
      have : ev w (Hmu D L ε μ) = inner ℂ (act U w') (act (Hmu D L ε μ) (act U w')) := by rw [hw', back]; rfl
      rw [this]; unfold ev
      rw [Hmu_U hD ε μ hs, inner_act_left, ← act_mul, u2, act_one, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have e3 : ‖w‖ = ‖w'‖ := by conv_lhs => rw [← back w]
                               exact nU _
    rw [e2, e3, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]
  refine normProj_conj u2 h ?_ ?_
  · rintro w ⟨a, b⟩
    refine ⟨sec_inv hc w a, ?_⟩; rw [hmin]; exact eig w a b
  · rintro w ⟨a, b⟩
    have hs : Sector L (act Uᴴ w) := sec_inv hc.star w a
    refine ⟨hs, ?_⟩
    rw [← back w, Hmu_U hD ε μ hs, hmin, back] at b
    have b' := congrArg (act Uᴴ) b
    rw [← act_mul, u2, act_one, act_vsmul] at b'
    have hk0 : ((kap D ε : ℝ):ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    set x := act Uᴴ w
    have b2 : ((kap D ε : ℝ):ℂ) • act (Hel D L ε) x = ((kap D ε : ℝ):ℂ) • ((E:ℂ) • x) := by
      rw [eq_sub_of_add_eq b', ← sub_smul, smul_smul]; congr 1; push_cast; ring
    exact smul_right_injective _ hk0 b2
omit hD
/-! ### square group -/
def sqE (L : ℕ) (a b c : Bool) : Site L ≃ Site L where
  toFun := HI.sq L a b c
  invFun x := if c then ((if b then -x.2 else x.2), (if a then -x.1 else x.1)) else ((if a then -x.1 else x.1), (if b then -x.2 else x.2))
  left_inv x := by cases a <;> cases b <;> cases c <;> simp [HI.sq]
  right_inv x := by cases a <;> cases b <;> cases c <;> simp [HI.sq]
lemma sq_add (a b c : Bool) (x y : Site L) : HI.sq L a b c (x + y) = HI.sq L a b c x + HI.sq L a b c y := by
  cases a <;> cases b <;> cases c <;> simp [HI.sq] <;> first | (constructor <;> ring) | ring
/-- direction and orientation of the image of `e_j` -/
lemma sq_e1 (a b c j : Bool) : HI.sq L a b c (e1 L j) = if (if xor c j then b else a) then -e1 L (xor c j) else e1 L (xor c j) := by
  cases a <;> cases b <;> cases c <;> cases j <;> simp [HI.sq, e1]
def sqL (L : ℕ) [NeZero L] (a b c : Bool) : Link L ≃ Link L where
  toFun e := (if (if xor c e.2 then b else a) then HI.sq L a b c e.1 - e1 L (xor c e.2) else HI.sq L a b c e.1, xor c e.2)
  invFun e := ((sqE L a b c).symm (if (if e.2 then b else a) then e.1 + e1 L e.2 else e.1), xor c e.2)
  left_inv e := by
    obtain ⟨x, j⟩ := e
    refine Prod.ext ?_ (by cases c <;> cases j <;> rfl)
    show (sqE L a b c).symm _ = x
    rw [Equiv.symm_apply_eq]; show _ = HI.sq L a b c x
    dsimp only; split_ifs <;> simp
  right_inv e := by
    obtain ⟨x, j⟩ := e
    have e2 : xor c (xor c j) = j := by cases c <;> cases j <;> rfl
    refine Prod.ext ?_ e2
    dsimp only; rw [e2]
    have := fun z => (sqE L a b c).apply_symm_apply z
    have h : ∀ z, HI.sq L a b c ((sqE L a b c).symm z) = z := this
    rw [h]; split_ifs <;> simp
lemma sq_aut (a b c : Bool) : Aut L (sqE L a b c) (sqL L a b c) := ⟨fun e => by
  obtain ⟨x, j⟩ := e
  have h1 : HI.sq L a b c (x + e1 L j) = _ := (sq_add a b c x (e1 L j)).trans (by rw [sq_e1])
  by_cases h : (if xor c j then b else a) = true
  · right
    constructor
    · show (if _ then _ else _) = HI.sq L a b c (x + e1 L j); rw [h1, if_pos h, if_pos h, sub_eq_add_neg]
    · show (if _ then _ else _) + _ = HI.sq L a b c x; rw [if_pos h]; exact sub_add_cancel _ _
  · left
    constructor
    · show (if _ then _ else _) = HI.sq L a b c x; rw [if_neg h]
    · show (if _ then _ else _) + _ = HI.sq L a b c (x + e1 L j); rw [h1, if_neg h, if_neg h]; rfl⟩
lemma ex_cj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (ρ A : Matrix n n ℂ) : ex (cj U ρ) (cj U A) = ex ρ A := by
  unfold ex; rw [← cj_mul h2]; unfold cj; rw [trace_mul_cycle, h2, one_mul]
/-- `ρ_L` is invariant under every automorphism of the torus graph -/
theorem rhoL_cov {g : Site L ≃ Site L} {gl : Link L ≃ Link L} (hg : Aut L g gl) {U : FOp L} (hU : Im (oT L) g U) {ε : ℝ} {ρ : FOp L}
    (h : IsRhoL D L ε ρ) : cj U ρ = ρ := low_cov hU (cov_Hel hg hU ε) h
lemma corr_cov {g : Site L ≃ Site L} {gl : Link L ≃ Link L} (hg : Aut L g gl) {ε : ℝ} {ρ : FOp L} (h : IsRhoL D L ε ρ) (x y : Site L) :
    ex ρ ((Dt L (g x))ᴴ * Dt L (g y)) = ex ρ ((Dt L x)ᴴ * Dt L y) := by
  obtain ⟨U, hU, -⟩ := exists_im (oT L) (oT_inj L) g
  rw [← ex_cj hU.u2 ρ ((Dt L x)ᴴ * Dt L y), rhoL_cov hg hU h, cj_mul hU.u2, cj_star]
  unfold Dt; rw [cov_Dop hU, cov_Dop hU]
/-- **last sentence of Lemma I.14** -/
theorem rhoL_square {ε : ℝ} {ρ : FOp L} (h : IsRhoL D L ε ρ) (a b c : Bool) (y : Site L) :
    ex ρ ((Dt L 0)ᴴ * Dt L (HI.sq L a b c y)) = ex ρ ((Dt L 0)ᴴ * Dt L y) := by
  have := corr_cov (sq_aut a b c) h 0 y
  have h0 : sqE L a b c 0 = 0 := by show HI.sq L a b c 0 = 0; cases a <;> cases b <;> cases c <;> simp [HI.sq]
  rw [h0] at this; exact this
end Rho
#print axioms Urot_unit
#print axioms rhoT_of_rhoL
#print axioms rhoL_square
end FH.HR
