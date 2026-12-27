/-
FH.P_Geo: **the rotated Hamiltonian of Part A on any finite oriented graph, with spatial tilts** (A.3, (A7), (A13), Remark (c) after Lemma A.5, l. 332).
`S` plaquettes with an order `o`, `I` the bonds, bond `e` oriented from `fs e` to `sn e`, `θ e` the tilt: an up electron that moves from `fs e` to `sn e` gets the factor `e^{θ e}`,
one that moves back gets `e^{-θ e}`; `S₁, S₂` are built by the same formulas; since they are not skew for `θ ≠ 0`, `e^{-εS₁}` is the inverse, not the adjoint.
The subtraction is `ε² ∑_e φ_e`, `φ_e = v₀ + f(q_x+q_y)`, over the bonds present (A13), so the definition is right for tori of any sides and for open rectangles.
Proved: `gH(θ)† = gH(-θ)`, reality, covariance under automorphisms (an automorphism that reverses bonds changes the sign of `θ`), smoothness in `θ`. No axioms, no `sorry`.
-/
import FH.P_Exp

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX

section defs
variable (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ)
/-- tilt factor: only the up spin is tilted -/
def tl (σ : Bool) (θ : ℝ) : ℝ := if σ then Real.exp θ else 1
/-- `W_e` with a tilt; `c†_{x} c_{y}` moves an electron from `y` to `x` -/
def WT (r : ℝ) (x y : S) (θ : ℝ) : Matrix (S → Loc) (S → Loc) ℂ :=
  -(∑ i : ZMod 4, ∑ j : ZMod 4, ∑ σ : Bool, (Tm r i j : ℂ) •
      ((tl σ (-θ) : ℂ) • ((cOp o x (i,σ))ᴴ * cOp o y (j,σ)) + (tl σ θ : ℂ) • ((cOp o x (i,σ))ᴴ * cOp o y (j,σ))ᴴ))
/-- the symmetric charge of one plaquette, `q_x = (𝒩_x - 2)/2` -/
def qq (x : S) : Matrix (S → Loc) (S → Loc) ℂ := emb x (diagonal fun s : Loc => ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ))
def QS (S : Type) [Fintype S] [DecidableEq S] : Matrix (S → Loc) (S → Loc) ℂ := ∑ x : S, qq x
variable {I : Type} [Fintype I] (fs sn : I → S) (θ : I → ℝ)
def gW (e : I) : Matrix (S → Loc) (S → Loc) ℂ := WT o D.r (fs e) (sn e) (θ e)
def gs2 (e : I) : Finset S := {fs e, sn e}
def gS1e (e : I) : Matrix (S → Loc) (S → Loc) ℂ := D.SX o (gs2 fs sn e) (gW D o fs sn θ e)
def gS1 : Matrix (S → Loc) (S → Loc) ℂ := ∑ e : I, gS1e D o fs sn θ e
def gB (e : I) : Matrix (S → Loc) (S → Loc) ℂ := gW D o fs sn θ e - (1/2:ℂ) • D.offX (gs2 fs sn e) (gW D o fs sn θ e)
/-- (A7) -/
def gA2 (e e' : I) : Matrix (S → Loc) (S → Loc) ℂ := gS1e D o fs sn θ e * gB D o fs sn θ e' - gB D o fs sn θ e' * gS1e D o fs sn θ e
def gS2 : Matrix (S → Loc) (S → Loc) ℂ := ∑ e : I, ∑ e' : I,
  if (gs2 fs sn e ∩ gs2 fs sn e').Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn e') (gA2 D o fs sn θ e e') else 0
/-- the electron Hamiltonian after subtraction of the one-plaquette constants, `∑ h_x + ε ∑ W_e` -/
def gHel (ε : ℝ) : Matrix (S → Loc) (S → Loc) ℂ := ∑ x, D.hx o x + (ε:ℂ) • ∑ e : I, gW D o fs sn θ e
def gU (ε : ℝ) : Matrix (S → Loc) (S → Loc) ℂ := E (((ε^2:ℝ):ℂ) • gS2 D o fs sn θ) * E ((ε:ℂ) • gS1 D o fs sn θ)
/-- the inverse of `gU` -/
def gV (ε : ℝ) : Matrix (S → Loc) (S → Loc) ℂ := E (-((ε:ℂ) • gS1 D o fs sn θ)) * E (-(((ε^2:ℝ):ℂ) • gS2 D o fs sn θ))
/-- `∑_e φ_e`, `φ_e = v₀ + f(q_x+q_y)` (after Lemma A.4) -/
def gPhi : Matrix (S → Loc) (S → Loc) ℂ := ∑ e : I, ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (fs e) + qq (sn e)))
/-- **`Ĥ` of (A13)** on the graph, with tilts -/
def gH (ε : ℝ) : Matrix (S → Loc) (S → Loc) ℂ :=
  (((D.aStar * ε^2)⁻¹ : ℝ) : ℂ) • (gU D o fs sn θ ε * gHel D o fs sn θ ε * gV D o fs sn θ ε - ((ε^2 : ℝ):ℂ) • gPhi D fs sn)
end defs

section lem
variable {D : Local} {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {I : Type} [Fintype I] {fs sn : I → S} {θ : I → ℝ}
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
lemma gU_gV (ε : ℝ) : gV D o fs sn θ ε * gU D o fs sn θ ε = 1 := by
  unfold gU gV
  calc _ = E (-((ε:ℂ) • gS1 D o fs sn θ)) * (E (-(((ε^2:ℝ):ℂ) • gS2 D o fs sn θ)) * E (((ε^2:ℝ):ℂ) • gS2 D o fs sn θ)) * E ((ε:ℂ) • gS1 D o fs sn θ) := by simp only [mul_assoc]
    _ = 1 := by rw [E_neg_mul, mul_one, E_neg_mul]

/-! ### adjoint -/
lemma SX_star (X : Finset S) (A : MM) : (D.SX o X A)ᴴ = -D.SX o X Aᴴ := by
  unfold Local.SX
  simp only [conjTranspose_sub, conjTranspose_mul, show (D.PX X : MM)ᴴ = D.PX X from PX_herm D X, show (D.RX o X)ᴴ = D.RX o X from RX_herm D o X]
  simp only [mul_assoc]; abel
lemma offX_star (X : Finset S) (A : MM) : (D.offX X A)ᴴ = D.offX X Aᴴ := by
  unfold Local.offX
  simp only [conjTranspose_add, conjTranspose_mul, show (D.PX X : MM)ᴴ = D.PX X from PX_herm D X, show (D.QX X : MM)ᴴ = D.QX X from QX_herm D X]
  simp only [mul_assoc]; abel
lemma WT_star (r : ℝ) (x y : S) (t : ℝ) : (WT o r x y t)ᴴ = WT o r x y (-t) := by
  unfold WT
  simp only [conjTranspose_neg, conjTranspose_sum, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by rw [add_comm]
lemma gW_star (e : I) : (gW D o fs sn θ e)ᴴ = gW D o fs sn (-θ) e := WT_star _ _ _ _
lemma gS1e_star (e : I) : (gS1e D o fs sn θ e)ᴴ = -gS1e D o fs sn (-θ) e := by unfold gS1e; rw [SX_star, gW_star]
lemma gS1_star : (gS1 D o fs sn θ)ᴴ = -gS1 D o fs sn (-θ) := by unfold gS1; rw [conjTranspose_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => gS1e_star e
lemma gB_star (e : I) : (gB D o fs sn θ e)ᴴ = gB D o fs sn (-θ) e := by
  unfold gB; rw [conjTranspose_sub, conjTranspose_smul, offX_star, gW_star]; congr 2; simp
lemma gA2_star (e e' : I) : (gA2 D o fs sn θ e e')ᴴ = gA2 D o fs sn (-θ) e e' := by
  unfold gA2; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, gB_star, gS1e_star]; noncomm_ring
lemma gS2_star : (gS2 D o fs sn θ)ᴴ = -gS2 D o fs sn (-θ) := by
  unfold gS2; rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  split_ifs
  · rw [SX_star, gA2_star]
  · simp
lemma gU_star (ε : ℝ) : (gU D o fs sn θ ε)ᴴ = gV D o fs sn (-θ) ε := by
  unfold gU gV; rw [conjTranspose_mul, E_star, E_star, conjTranspose_smul, conjTranspose_smul, gS1_star, gS2_star, smul_neg, smul_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]
lemma gV_star (ε : ℝ) : (gV D o fs sn θ ε)ᴴ = gU D o fs sn (-θ) ε := by
  have := gU_star (D := D) (o := o) (fs := fs) (sn := sn) (θ := -θ) ε
  rw [neg_neg] at this; rw [← this, conjTranspose_conjTranspose]
lemma qq_star (x : S) : (qq x : MM)ᴴ = qq x := by
  unfold qq; rw [emb_star]; congr 1; exact herm_diag _
lemma QS_star : (QS S)ᴴ = QS S := by unfold QS; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => qq_star x
lemma gPhi_star : (gPhi D fs sn : MM)ᴴ = gPhi D fs sn := by
  unfold gPhi; rw [conjTranspose_sum]; refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, qq_star, qq_star, conjTranspose_one]; simp only [Complex.star_def, Complex.conj_ofReal]
lemma gHel_star (ε : ℝ) : (gHel D o fs sn θ ε)ᴴ = gHel D o fs sn (-θ) ε := by
  unfold gHel; rw [conjTranspose_add, conjTranspose_smul, conjTranspose_sum, conjTranspose_sum]
  simp only [gW_star, show ∀ x, (D.hx o x)ᴴ = D.hx o x from fun x => hx_herm D o x, Complex.star_def, Complex.conj_ofReal]
/-- **transposition reverses the tilt** -/
theorem gH_star (ε : ℝ) : (gH D o fs sn θ ε)ᴴ = gH D o fs sn (-θ) ε := by
  unfold gH
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_smul, gU_star, gV_star, gHel_star, gPhi_star]
  simp only [Complex.star_def, Complex.conj_ofReal, mul_assoc]

/-! ### reality -/
lemma WT_RM (r : ℝ) (x y : S) (t : ℝ) : RM (WT o r x y t) := by
  have hop : ∀ m k, RM ((cOp o x m)ᴴ * cOp o y k) := fun m k => (cOp_RM _ _ _).st.mul (cOp_RM _ _ _)
  unfold WT
  have a := RM.rs (-1) (RM.sum Finset.univ fun i : ZMod 4 => RM.sum Finset.univ fun j : ZMod 4 => RM.sum Finset.univ fun σ : Bool =>
    RM.rs (Tm r i j) ((RM.rs (tl σ (-t)) (hop (i,σ) (j,σ))).add (RM.rs (tl σ t) (hop (i,σ) (j,σ)).st)))
  rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at a
lemma gW_RM (e : I) : RM (gW D o fs sn θ e) := WT_RM _ _ _ _
lemma gS1e_RM (e : I) : RM (gS1e D o fs sn θ e) := SX_RM D _ _ (gW_RM e)
lemma gS1_RM : RM (gS1 D o fs sn θ) := RM.sm _ fun e _ => gS1e_RM e
lemma gB_RM (e : I) : RM (gB D o fs sn θ e) := (gW_RM e).sub (by have := RM.rs (1/2) (offX_RM D (gs2 fs sn e) (gW_RM (D := D) (o := o) (fs := fs) (sn := sn) (θ := θ) e)); push_cast at this; exact this)
lemma gA2_RM (e e' : I) : RM (gA2 D o fs sn θ e e') := ((gS1e_RM e).mul (gB_RM e')).sub ((gB_RM e').mul (gS1e_RM e))
lemma RM_zero {n : Type} [Fintype n] [DecidableEq n] : RM (0 : Matrix n n ℂ) := fun i j => by simp
lemma gS2_RM : RM (gS2 D o fs sn θ) := RM.sm _ fun e _ => RM.sm _ fun e' _ => by
  split_ifs
  · exact SX_RM D _ _ (gA2_RM e e')
  · exact RM_zero
lemma RM_neg {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : RM A) : RM (-A) := by simpa using RM_zero.sub h
lemma gU_RM (ε : ℝ) : RM (gU D o fs sn θ ε) := (RM.expE (RM.rs _ gS2_RM)).mul (RM.expE (RM.rs _ gS1_RM))
lemma gV_RM (ε : ℝ) : RM (gV D o fs sn θ ε) := (RM.expE (RM_neg (RM.rs _ gS1_RM))).mul (RM.expE (RM_neg (RM.rs _ gS2_RM)))
lemma qq_RM (x : S) : RM (qq x : MM) := emb_RM x (RM.dg _)
lemma QS_RM : RM (QS S) := RM.sm _ fun x _ => qq_RM x
lemma gPhi_RM : RM (gPhi D fs sn : MM) := RM.sm _ fun e _ => (RM.rs _ RM.one).add (RM.rs _ ((qq_RM _).add (qq_RM _)))
lemma gHel_RM (ε : ℝ) : RM (gHel D o fs sn θ ε) := (RM.sm _ fun x _ => hx_RM D o x).add (RM.rs _ (RM.sm _ fun e _ => gW_RM e))
/-- **reality in the occupation basis**, with real tilts -/
theorem gH_RM (ε : ℝ) : RM (gH D o fs sn θ ε) := RM.rs _ ((((gU_RM ε).mul (gHel_RM ε)).mul (gV_RM ε)).sub (RM.rs _ gPhi_RM))

/-! ### smoothness in the tilt -/
lemma tl_diff (σ : Bool) {t : ℝ → ℝ} (h : Differentiable ℝ t) : Differentiable ℝ fun x => ((tl σ (t x) : ℝ) : ℂ) := by
  unfold tl; cases σ
  · simp
  · simp only [if_true]; exact Complex.ofRealCLM.differentiable.comp h.exp
lemma SX_dm (X : Finset S) {f : ℝ → MM} (h : Dm f) : Dm fun x => D.SX o X (f x) := (((Dm.const _).mul h).mul (Dm.const _)).sub (((Dm.const _).mul h).mul (Dm.const _))
lemma offX_dm (X : Finset S) {f : ℝ → MM} (h : Dm f) : Dm fun x => D.offX X (f x) := (((Dm.const _).mul h).mul (Dm.const _)).add (((Dm.const _).mul h).mul (Dm.const _))
variable {Θ : ℝ → I → ℝ} (hΘ : ∀ e, Differentiable ℝ fun x => Θ x e)
include hΘ
lemma gW_dm (e : I) : Dm fun x => gW D o fs sn (Θ x) e := by
  unfold gW WT
  refine Dm.neg (Dm.sum _ fun i _ => Dm.sum _ fun j _ => Dm.sum _ fun σ _ => Dm.csmul _ (Dm.add ?_ ?_))
  · exact Dm.smul (tl_diff σ (hΘ e).neg) (Dm.const _)
  · exact Dm.smul (tl_diff σ (hΘ e)) (Dm.const _)
lemma gS1e_dm (e : I) : Dm fun x => gS1e D o fs sn (Θ x) e := SX_dm _ (gW_dm hΘ e)
lemma gB_dm (e : I) : Dm fun x => gB D o fs sn (Θ x) e := (gW_dm hΘ e).sub (Dm.csmul _ (offX_dm _ (gW_dm hΘ e)))
lemma gS1_dm : Dm fun x => gS1 D o fs sn (Θ x) := Dm.sum _ fun e _ => gS1e_dm hΘ e
lemma gA2_dm (e e' : I) : Dm fun x => gA2 D o fs sn (Θ x) e e' := ((gS1e_dm hΘ e).mul (gB_dm hΘ e')).sub ((gB_dm hΘ e').mul (gS1e_dm hΘ e))
lemma gS2_dm : Dm fun x => gS2 D o fs sn (Θ x) := Dm.sum _ fun e _ => Dm.sum _ fun e' _ => by
  split_ifs
  · exact SX_dm _ (gA2_dm hΘ e e')
  · exact Dm.const _
theorem gH_dm (ε : ℝ) : Dm fun x => gH D o fs sn (Θ x) ε := by
  unfold gH gU gV gHel
  have s1 := gS1_dm (D := D) (o := o) (fs := fs) (sn := sn) hΘ
  have s2 := gS2_dm (D := D) (o := o) (fs := fs) (sn := sn) hΘ
  refine Dm.csmul _ (Dm.sub (Dm.mul (Dm.mul (Dm.mul ?_ ?_) ?_) (Dm.mul ?_ ?_)) (Dm.const _))
  · exact (Dm.csmul _ s2).exp
  · exact (Dm.csmul _ s1).exp
  · exact (Dm.const _).add (Dm.csmul _ (Dm.sum _ fun e _ => gW_dm hΘ e))
  · exact (Dm.csmul _ s1).neg.exp
  · exact (Dm.csmul _ s2).neg.exp
end lem

/-! ### covariance -/
section cov
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {I : Type} [Fintype I] {fs sn : I → S} {θ θ' : I → ℝ}
/-- automorphism of the oriented graph that carries the tilts `θ` to `θ'`: on a reversed bond the sign changes -/
structure AutT (fs sn : I → S) (θ θ' : I → ℝ) (g : S ≃ S) (gl : I ≃ I) : Prop where
  h : ∀ e, (fs (gl e) = g (fs e) ∧ sn (gl e) = g (sn e) ∧ θ' (gl e) = θ e) ∨ (fs (gl e) = g (sn e) ∧ sn (gl e) = g (fs e) ∧ θ' (gl e) = -θ e)
variable {g : S ≃ S} {gl : I ≃ I} (hg : AutT fs sn θ θ' g gl) {U : Matrix (S → Loc) (S → Loc) ℂ} (hU : Im o g U)
lemma Tm_symm (r : ℝ) (i j : ZMod 4) : Tm r i j = Tm r j i := by
  unfold Tm; congr 2; congr 1
  · have : j = i + 2 ↔ i = j + 2 := by revert i j; decide
    simp only [this]
  · have : j = i ↔ i = j := eq_comm
    simp only [this]
lemma WT_symm (r : ℝ) (x y : S) (t : ℝ) : WT o r x y t = WT o r y x (-t) := by
  unfold WT; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Tm_symm r j i, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, neg_neg, add_comm]
include hU in
lemma cov_WT (r : ℝ) (x y : S) (t : ℝ) : cj U (WT o r x y t) = WT o r (g x) (g y) t := by
  unfold WT; simp only [cj_add, cj_neg, cj_smul, cj_sum, cj_star (_ᴴ * _), cov_hop hU]
include hg in
lemma gs2_im (e : I) : (gs2 fs sn e).image g = gs2 fs sn (gl e) := by
  unfold gs2; rw [Finset.image_insert, Finset.image_singleton]
  rcases hg.h e with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b]
  exact Finset.pair_comm _ _
include hU in
lemma cov_qq (x : S) : cj U (qq x) = qq (g x) := cov_emb hU (ev_diag _) x
include hU in
lemma cov_QS : cj U (QS S) = QS S := by unfold QS; rw [cj_sum]; simp only [cov_qq hU]; exact Equiv.sum_comp g fun x => (qq x : Matrix (S → Loc) (S → Loc) ℂ)
include hg hU
lemma cov_gPhi : cj U (gPhi D fs sn) = gPhi D fs sn := by
  unfold gPhi; rw [cj_sum]; simp only [cj_add, cj_smul, cj_one hU.u1, cov_qq hU]
  rw [← Equiv.sum_comp gl fun e => ((D.v0 : ℂ) • (1 : Matrix (S → Loc) (S → Loc) ℂ) + (D.f : ℂ) • (qq (fs e) + qq (sn e)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases hg.h e with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b]
  rw [add_comm (qq (g (fs e)))]
lemma cov_gW (e : I) : cj U (gW D o fs sn θ e) = gW D o fs sn θ' (gl e) := by
  unfold gW; rw [cov_WT hU]
  rcases hg.h e with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c]
  exact WT_symm _ _ _ _
lemma cov_gHel (ε : ℝ) : cj U (gHel D o fs sn θ ε) = gHel D o fs sn θ' ε := by
  unfold gHel; rw [cj_add, cj_smul, cj_sum, cj_sum]; simp only [cov_hx hU, cov_gW hg hU]
  rw [Equiv.sum_comp g fun x => D.hx o x, Equiv.sum_comp gl fun e => gW D o fs sn θ' e]
include hD
lemma cov_gS1e (e : I) : cj U (gS1e D o fs sn θ e) = gS1e D o fs sn θ' (gl e) := by unfold gS1e; rw [cov_SX hD hU, cov_gW hg hU, gs2_im hg]
lemma cov_gS1 : cj U (gS1 D o fs sn θ) = gS1 D o fs sn θ' := by
  unfold gS1; rw [cj_sum]; simp only [cov_gS1e hD hg hU]; exact Equiv.sum_comp gl fun e => gS1e D o fs sn θ' e
lemma cov_gB (e : I) : cj U (gB D o fs sn θ e) = gB D o fs sn θ' (gl e) := by unfold gB; rw [cj_sub, cj_smul, cov_offX hD hU, cov_gW hg hU, gs2_im hg]
lemma cov_gA2 (e e' : I) : cj U (gA2 D o fs sn θ e e') = gA2 D o fs sn θ' (gl e) (gl e') := by
  unfold gA2; simp only [cj_sub, cj_mul hU.u2, cov_gB hD hg hU, cov_gS1e hD hg hU]
lemma cov_gS2 : cj U (gS2 D o fs sn θ) = gS2 D o fs sn θ' := by
  unfold gS2; simp only [cj_sum]
  have : ∀ e e', cj U (if (gs2 fs sn e ∩ gs2 fs sn e').Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn e') (gA2 D o fs sn θ e e') else 0)
      = (if (gs2 fs sn (gl e) ∩ gs2 fs sn (gl e')).Nonempty then D.SX o (gs2 fs sn (gl e) ∪ gs2 fs sn (gl e')) (gA2 D o fs sn θ' (gl e) (gl e')) else 0) := by
    intro e e'
    have h1 : (gs2 fs sn (gl e) ∩ gs2 fs sn (gl e')).Nonempty ↔ (gs2 fs sn e ∩ gs2 fs sn e').Nonempty := by
      rw [← gs2_im hg, ← gs2_im hg, ← Finset.image_inter _ _ g.injective, Finset.image_nonempty]
    simp only [h1]
    split_ifs
    · rw [cov_SX hD hU, cov_gA2 hD hg hU, Finset.image_union, gs2_im hg, gs2_im hg]
    · exact cj_zero
  simp only [this]
  rw [Equiv.sum_comp gl fun e => ∑ e', if (gs2 fs sn e ∩ gs2 fs sn (gl e')).Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn (gl e')) (gA2 D o fs sn θ' e (gl e')) else 0]
  exact Finset.sum_congr rfl fun e _ => Equiv.sum_comp gl fun e' => if (gs2 fs sn e ∩ gs2 fs sn e').Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn e') (gA2 D o fs sn θ' e e') else 0
/-- **covariance** (Lemma A.5(8)) with tilts -/
theorem cov_gH (ε : ℝ) : cj U (gH D o fs sn θ ε) = gH D o fs sn θ' ε := by
  unfold gH gU gV
  simp only [cj_smul, cj_sub, cj_mul hU.u2, E_cj hU.u1 hU.u2, cj_neg, cov_gS1 hD hg hU, cov_gS2 hD hg hU, cov_gHel hg hU, cov_gPhi hg hU]
end cov

/-- relabelling of the bonds -/
theorem gH_reindex (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I J : Type} [Fintype I] [Fintype J] (k : I ≃ J) (fs sn : J → S) (θ : J → ℝ) (ε : ℝ) :
    gH D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) ε = gH D o fs sn θ ε := by
  have w : ∀ e, gW D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) e = gW D o fs sn θ (k e) := fun e => rfl
  have s1e : ∀ e, gS1e D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) e = gS1e D o fs sn θ (k e) := fun e => rfl
  have a2 : ∀ e e', gA2 D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) e e' = gA2 D o fs sn θ (k e) (k e') := fun e e' => rfl
  have g2 : ∀ e, gs2 (fun e => fs (k e)) (fun e => sn (k e)) e = gs2 fs sn (k e) := fun e => rfl
  have s1 : gS1 D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) = gS1 D o fs sn θ := by
    unfold gS1; simp only [s1e]; exact Equiv.sum_comp k fun e => gS1e D o fs sn θ e
  have s2 : gS2 D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) = gS2 D o fs sn θ := by
    unfold gS2; simp only [a2, g2]
    rw [Equiv.sum_comp k fun e => ∑ e', if (gs2 fs sn e ∩ gs2 fs sn (k e')).Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn (k e')) (gA2 D o fs sn θ e (k e')) else 0]
    exact Finset.sum_congr rfl fun e _ => Equiv.sum_comp k fun e' => if (gs2 fs sn e ∩ gs2 fs sn e').Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn e') (gA2 D o fs sn θ e e') else 0
  have hh : gHel D o (fun e => fs (k e)) (fun e => sn (k e)) (fun e => θ (k e)) ε = gHel D o fs sn θ ε := by
    unfold gHel; simp only [w]; rw [Equiv.sum_comp k fun e => gW D o fs sn θ e]
  have ph : (gPhi D (fun e => fs (k e)) (fun e => sn (k e)) : Matrix (S → Loc) (S → Loc) ℂ) = gPhi D fs sn := by
    unfold gPhi; exact Equiv.sum_comp k fun e => ((D.v0 : ℂ) • (1 : Matrix (S → Loc) (S → Loc) ℂ) + (D.f : ℂ) • (qq (fs e) + qq (sn e)))
  unfold gH gU gV; rw [s1, s2, hh, ph]
end FH.P
#print axioms FH.P.gH_star
#print axioms FH.P.gH_RM
#print axioms FH.P.gH_dm
#print axioms FH.P.cov_gH
#print axioms FH.P.gH_reindex
