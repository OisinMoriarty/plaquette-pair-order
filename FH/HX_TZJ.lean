/-
FH.HX_TZJ: transport of the rotated Hamiltonian of FH.P_Geo between two finite graphs with different site sets and different orders of the sites
(`Tp`): unitary implementers, relabelling, inclusion of a tile. The ground energy `gE` depends on the graph only (`gE_iso`). Used for Lemma G.1.
-/
import FH.HX_TZI
import FH.P_All

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

/-! ## the functional calculus through any diagonalisation -/
lemma fcal_W {n : Type} [Fintype n] [DecidableEq n] {A W : Matrix n n ℂ} (h1 : W * Wᴴ = 1) (h2 : Wᴴ * W = 1) {d : n → ℝ} (h : A = W * diagonal (fun i => (d i : ℂ)) * Wᴴ) (f : ℝ → ℂ) :
    HI.fcal A f = W * diagonal (fun i => f (d i)) * Wᴴ := by
  have hA : Herm A := by
    unfold Herm; rw [h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]; congr 3
    funext i; simp
  have e0 : A * W = W * diagonal fun i => (d i : ℂ) := by rw [h, mul_assoc, h2, mul_one]
  have key : HI.fcal A f * W = W * diagonal fun i => f (d i) := by
    ext i j
    have e1 := fcal_eig hA f (W * diagonal (Pi.single j 1)) (d j) (by
      rw [← mul_assoc, e0]; ext a b
      rw [mul_diagonal, mul_diagonal, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
      by_cases hb : b = j
      · subst hb; simp; ring
      · simp [Pi.single_eq_of_ne hb])
    have := congrFun (congrFun e1 i) j
    rw [← mul_assoc, mul_diagonal, Matrix.smul_apply, mul_diagonal] at this
    simp only [Pi.single_eq_same, mul_one, smul_eq_mul] at this
    rw [this, mul_diagonal, mul_comm]
  rw [← key, mul_assoc, h1, mul_one]

section TpD
variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
/-- a unital `*`-homomorphism that carries the even operators of the site `x` to those of `g x` -/
structure Tp (o : S → ℕ) (o' : S' → ℕ) (g : S → S') (ρ : Matrix (S → Loc) (S → Loc) ℂ → Matrix (S' → Loc) (S' → Loc) ℂ) : Prop where
  inj : Function.Injective g
  add : ∀ A B, ρ (A + B) = ρ A + ρ B
  mul : ∀ A B, ρ (A * B) = ρ A * ρ B
  smul : ∀ (c : ℂ) A, ρ (c • A) = c • ρ A
  one : ρ 1 = 1
  star : ∀ A, ρ Aᴴ = (ρ A)ᴴ
  fc : ∀ A, Herm A → ∀ f, ρ (HI.fcal A f) = HI.fcal (ρ A) f
  hop : ∀ x y m k, ρ ((cOp o x m)ᴴ * cOp o y k) = (cOp o' (g x) m)ᴴ * cOp o' (g y) k
  em : ∀ O, EvL O → ∀ x, ρ (HI.emb x O) = HI.emb (g x) O
variable {o : S → ℕ} {o' : S' → ℕ} {g : S → S'} {ρ : Matrix (S → Loc) (S → Loc) ℂ → Matrix (S' → Loc) (S' → Loc) ℂ} (h : Tp o o' g ρ)
include h
lemma Tp.zero : ρ 0 = 0 := by have := h.smul 0 0; rwa [zero_smul, zero_smul] at this
lemma Tp.neg (A) : ρ (-A) = -ρ A := by rw [← neg_one_smul ℂ, h.smul, neg_one_smul]
lemma Tp.sub (A B) : ρ (A - B) = ρ A - ρ B := by rw [sub_eq_add_neg, h.add, h.neg, ← sub_eq_add_neg]
lemma Tp.sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (S → Loc) (S → Loc) ℂ) : ρ (∑ i ∈ s, F i) = ∑ i ∈ s, ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]
lemma Tp.comp {S'' : Type} [Fintype S''] [DecidableEq S''] {o'' : S'' → ℕ} {g' : S' → S''} {ρ'} (h' : Tp o' o'' g' ρ') : Tp o o'' (g' ∘ g) (ρ' ∘ ρ) where
  inj := h'.inj.comp h.inj
  add A B := by simp only [Function.comp, h.add, h'.add]
  mul A B := by simp only [Function.comp, h.mul, h'.mul]
  smul c A := by simp only [Function.comp, h.smul, h'.smul]
  one := by simp only [Function.comp, h.one, h'.one]
  star A := by simp only [Function.comp, h.star, h'.star]
  fc A hA f := by
    have : Herm (ρ A) := by unfold Herm; rw [← h.star, hA]
    simp only [Function.comp]; rw [h.fc A hA, h'.fc _ this]
  hop x y m k := by simp only [Function.comp, h.hop, h'.hop]
  em O hO x := by simp only [Function.comp, h.em O hO, h'.em O hO]
/-! ### the letters -/
variable {D : Local} (hD : D.Good)
lemma Tp.Wop (r : ℝ) (x y : S) : ρ (HI.Wop o r x y) = HI.Wop o' r (g x) (g y) := by
  unfold HI.Wop; simp only [h.neg, h.sum, h.smul, h.add, h.star (_ᴴ * _), h.hop]
lemma Tp.hRaw (x : S) : ρ (HI.hRaw o x) = HI.hRaw o' (g x) := by
  unfold HI.hRaw; simp only [h.neg, h.sum, h.smul, h.add, h.mul (_ᴴ * _) (_ᴴ * _), h.star (_ᴴ * _), h.hop]
lemma Tp.hx (x : S) : ρ (D.hx o x) = D.hx o' (g x) := by
  unfold Local.hx; rw [h.sub, h.sub, h.smul, h.smul, h.one, h.hRaw, h.em _ (ev_diag _)]
include hD in
lemma Tp.PX (X : Finset S) : ρ (D.PX X) = D.PX (X.image g) := by
  induction X using Finset.induction_on with
  | empty => rw [Finset.image_empty, PX_emp, PX_emp, h.one]
  | insert x X hx ih =>
    rw [PX_ins hD hx, h.mul, ih, Finset.image_insert, PX_ins hD]
    · unfold Local.pS; rw [h.em _ (ev_p hD)]
    · intro k; obtain ⟨y, hy, e⟩ := Finset.mem_image.mp k; exact hx (h.inj e ▸ hy)
lemma Tp.RX (X : Finset S) : ρ (D.RX o X) = D.RX o' (X.image g) := by
  unfold Local.RX
  rw [h.fc _ (by unfold Herm; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun x _ => hx_herm D o x), h.sum, Finset.sum_image fun a _ b _ e => h.inj e]
  simp only [h.hx]
include hD in
lemma Tp.SX (X : Finset S) (A) : ρ (D.SX o X A) = D.SX o' (X.image g) (ρ A) := by
  unfold Local.SX; simp only [h.sub, h.mul, h.RX, h.PX hD]
include hD in
lemma Tp.offX (X : Finset S) (A) : ρ (D.offX X A) = D.offX (X.image g) (ρ A) := by
  unfold Local.offX Local.QX; simp only [h.sub, h.add, h.mul, h.one, h.PX hD]
lemma Tp.exS {A} (hA : Skew A) : ρ (E A) = E (ρ A) := by
  have hB : Skew (ρ A) := by unfold Skew; rw [← h.star, show Aᴴ = -A from hA, h.neg]
  rw [← E_uexp hA, ← E_uexp hB]; unfold uexp; rw [h.fc _ (Kh hA), h.smul]
/-! ### the graph -/
variable {I : Type} [Fintype I] (fs sn : I → S)
abbrev z0 {I : Type} : I → ℝ := fun _ => 0
omit h in
lemma gW0 (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) (e : I) : gW D o fs sn z0 e = HI.Wop o D.r (fs e) (sn e) := by unfold gW; exact WT_zero _ _ _ _
lemma Tp.gW (e : I) : ρ (gW D o fs sn z0 e) = gW D o' (g ∘ fs) (g ∘ sn) z0 e := by rw [gW0 D o fs sn, h.Wop, gW0 D o' (g ∘ fs) (g ∘ sn)]; rfl
lemma gs2_g (e : I) : (gs2 fs sn e).image g = gs2 (g ∘ fs) (g ∘ sn) e := by unfold gs2; rw [Finset.image_insert, Finset.image_singleton]; rfl
include hD
lemma Tp.gS1e (e : I) : ρ (gS1e D o fs sn z0 e) = gS1e D o' (g ∘ fs) (g ∘ sn) z0 e := by unfold FH.P.gS1e; rw [h.SX hD, h.gW, gs2_g h]
lemma Tp.gB (e : I) : ρ (gB D o fs sn z0 e) = gB D o' (g ∘ fs) (g ∘ sn) z0 e := by unfold FH.P.gB; rw [h.sub, h.smul, h.offX hD, h.gW, gs2_g h]
lemma Tp.gA2 (e e' : I) : ρ (gA2 D o fs sn z0 e e') = gA2 D o' (g ∘ fs) (g ∘ sn) z0 e e' := by unfold FH.P.gA2; simp only [h.sub, h.mul, h.gS1e hD, h.gB hD]
/-- a term of `S₂` -/
def s2G (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) (e e' : I) : Matrix (S → Loc) (S → Loc) ℂ :=
  if (gs2 fs sn e ∩ gs2 fs sn e').Nonempty then D.SX o (gs2 fs sn e ∪ gs2 fs sn e') (FH.P.gA2 D o fs sn z0 e e') else 0
omit h hD in
lemma gS2_s2 : gS2 D o fs sn z0 = ∑ e, ∑ e', s2G D o fs sn e e' := rfl
lemma Tp.s2 (e e' : I) : ρ (s2G D o fs sn e e') = s2G D o' (g ∘ fs) (g ∘ sn) e e' := by
  unfold s2G
  have : (gs2 (g ∘ fs) (g ∘ sn) e ∩ gs2 (g ∘ fs) (g ∘ sn) e').Nonempty ↔ (gs2 fs sn e ∩ gs2 fs sn e').Nonempty := by
    rw [← gs2_g h, ← gs2_g h, ← Finset.image_inter _ _ h.inj, Finset.image_nonempty]
  simp only [this]; split_ifs
  · rw [h.SX hD, h.gA2 hD, Finset.image_union, gs2_g h, gs2_g h]
  · exact h.zero
end TpD

/-! ## the generator with fields -/
section gKd
variable (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) (ε μ u γ : ℝ)
/-- the fields: `-μQ - uS` on one site -/
def fl (μ u : ℝ) : Matrix Loc Loc ℂ := diagonal fun s : Loc => (((-μ * (((nup s : ℝ) + ndn s) / 2 - 1) - u * ((nup s : ℝ) - ndn s)) : ℝ) : ℂ)
/-- the pins -/
def pins : Matrix (S → Loc) (S → Loc) ℂ := ∑ x : S, (D.bF x + (D.bF x)ᴴ)
/-- `H_{μ,u,g}` on a graph -/
def gK : Matrix (S → Loc) (S → Loc) ℂ := gH D o fs sn z0 ε + ∑ x : S, HI.emb x (fl μ u) - (γ:ℂ) • pins D
def gE : ℝ := gs (gK D o fs sn ε μ u γ)
end gKd
lemma skS1 (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) : Skew (gS1 D o fs sn z0) := by
  unfold Skew; rw [gS1_star]; congr 2; funext e; simp
lemma skS2 (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) : Skew (gS2 D o fs sn z0) := by
  unfold Skew; rw [gS2_star]; congr 2; funext e; simp
/-- bijective transport -/
theorem Tp.gK {D : Local} (hD : D.Good) {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] {o : S → ℕ} {o' : S' → ℕ} {g : S ≃ S'} {ρ : Matrix (S → Loc) (S → Loc) ℂ → Matrix (S' → Loc) (S' → Loc) ℂ}
    (h : Tp o o' g ρ) {I : Type} [Fintype I] (fs sn : I → S) (ε μ u γ : ℝ) : ρ (gK D o fs sn ε μ u γ) = gK D o' (g ∘ fs) (g ∘ sn) ε μ u γ := by
  have s1 : ρ (gS1 D o fs sn z0) = gS1 D o' (g ∘ fs) (g ∘ sn) z0 := by unfold gS1; rw [h.sum]; simp only [h.gS1e hD]
  have s2 : ρ (gS2 D o fs sn z0) = gS2 D o' (g ∘ fs) (g ∘ sn) z0 := by rw [gS2_s2, gS2_s2, h.sum]; simp only [h.sum, h.s2 hD]
  have k1 := (skS1 D o fs sn).rsmul ε; have k2 := (skS2 D o fs sn).rsmul (ε^2)
  have n1 : Skew (-((ε:ℂ) • gS1 D o fs sn z0)) := by unfold Skew at k1 ⊢; rw [conjTranspose_neg, k1]
  have n2 : Skew (-(((ε^2:ℝ):ℂ) • gS2 D o fs sn z0)) := by unfold Skew at k2 ⊢; rw [conjTranspose_neg, k2]
  have hU : ρ (gU D o fs sn z0 ε) = gU D o' (g ∘ fs) (g ∘ sn) z0 ε := by unfold gU; rw [h.mul, h.exS k1, h.exS k2, h.smul, h.smul, s1, s2]
  have hV : ρ (gV D o fs sn z0 ε) = gV D o' (g ∘ fs) (g ∘ sn) z0 ε := by unfold gV; rw [h.mul, h.exS n1, h.exS n2, h.neg, h.neg, h.smul, h.smul, s1, s2]
  have qq' : ∀ x, ρ (qq x) = qq (g x) := fun x => h.em _ (ev_diag _) x
  have hh : ρ (gHel D o fs sn z0 ε) = gHel D o' (g ∘ fs) (g ∘ sn) z0 ε := by
    unfold gHel; rw [h.add, h.sum, h.smul, h.sum]; simp only [h.hx, h.gW]; rw [Equiv.sum_comp g fun x => D.hx o' x]
  have hp : ρ (gPhi D fs sn) = gPhi D (g ∘ fs) (g ∘ sn) := by unfold gPhi; rw [h.sum]; simp only [h.add, h.smul, h.one, qq']; rfl
  have hb : ρ (pins D) = pins D := by
    unfold pins; rw [h.sum]; simp only [h.add, h.star]
    have : ∀ x, ρ (D.bF x) = D.bF (g x) := fun x => h.em _ (ev_kb hD false true) x
    simp only [this]; exact Equiv.sum_comp g fun x => (D.bF x + (D.bF x)ᴴ : Matrix (S' → Loc) (S' → Loc) ℂ)
  have hf : ρ (∑ x : S, HI.emb x (fl μ u)) = ∑ x : S', HI.emb x (fl μ u) := by
    rw [h.sum]; simp only [show ∀ x, ρ (HI.emb x (fl μ u)) = HI.emb (g x) (fl μ u) from fun x => h.em _ (ev_diag _) x]
    exact Equiv.sum_comp g fun x => (HI.emb x (fl μ u) : Matrix (S' → Loc) (S' → Loc) ℂ)
  unfold FH.HX.Pm.gK gH; rw [h.sub, h.add, h.smul, h.smul, h.sub, h.mul, h.mul, h.smul, hU, hV, hh, hp, hb, hf]

/-! ## the instances -/
section inst
variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
lemma tp_im {o : S → ℕ} {g : S ≃ S} {U : Matrix (S → Loc) (S → Loc) ℂ} (hU : Im o g U) : Tp o o g (cj U) where
  inj := g.injective
  add := cj_add
  mul := cj_mul hU.u2
  smul := cj_smul
  one := cj_one hU.u1
  star := cj_star
  fc A _ f := cj_fcal hU.u1 hU.u2 A f
  hop x y m k := cov_hop hU x y m k
  em O hO x := cov_emb hU hO x
/-- relabelling of configurations -/
def aL (h : S ≃ S') : (S' → Loc) ≃ (S → Loc) := Equiv.arrowCongr h.symm (Equiv.refl _)
lemma aL_ap (h : S ≃ S') (s : S' → Loc) (x : S) : aL h s x = s (h x) := rfl
lemma emb_aL (h : S ≃ S') (x : S) (O : Matrix Loc Loc ℂ) : (HI.emb x O).submatrix (aL h) (aL h) = HI.emb (h x) O := by
  ext s t; rw [submatrix_apply, emb_entry, emb_entry]
  have : (∀ y, y ≠ x → aL h s y = aL h t y) ↔ ∀ y, y ≠ h x → s y = t y := by
    constructor
    · intro k y hy; obtain ⟨z, rfl⟩ := h.surjective y; exact k z fun e => hy (by rw [e])
    · intro k y hy; exact k (h y) (h.injective.ne hy)
  simp only [this]; rfl
lemma cOp_aL {o : S → ℕ} {o' : S' → ℕ} (h : S ≃ S') (ho : ∀ x y, o x < o y ↔ o' (h x) < o' (h y)) (x : S) (m : LMode) : (cOp o x m).submatrix (aL h) (aL h) = cOp o' (h x) m := by
  unfold cOp; rw [← submatrix_mul_equiv _ _ _ (aL h) _, emb_aL]; congr 1
  rw [submatrix_diagonal_equiv]; congr 1; funext s
  rw [Function.comp, ← Equiv.prod_comp h]; exact Finset.prod_congr rfl fun y _ => by simp only [ho y x, aL_ap]
lemma tp_re {o : S → ℕ} {o' : S' → ℕ} (h : S ≃ S') (ho : ∀ x y, o x < o y ↔ o' (h x) < o' (h y)) : Tp o o' h (fun A => A.submatrix (aL h) (aL h)) where
  inj := h.injective
  add _ _ := rfl
  mul A B := (submatrix_mul_equiv A B _ (aL h) _).symm
  smul _ _ := rfl
  one := submatrix_one_equiv _
  star A := (conjTranspose_submatrix A _ _).symm
  fc A hA f := by
    have e := eU_spec A hA
    have w1 : ((eU A hA).submatrix (aL h) (aL h)) * ((eU A hA).submatrix (aL h) (aL h))ᴴ = 1 := by rw [conjTranspose_submatrix, submatrix_mul_equiv, eU_mul, submatrix_one_equiv]
    have := fcal_W (A := A.submatrix (aL h) (aL h)) w1 (mul_eq_one_comm.mp w1) (d := fun i => eE A hA (aL h i)) (by
      nth_rewrite 1 [e]; rw [← submatrix_mul_equiv _ _ _ (aL h) _, ← submatrix_mul_equiv _ _ _ (aL h) _, submatrix_diagonal_equiv, conjTranspose_submatrix]; rfl) f
    rw [this, fcal_def hA, ← submatrix_mul_equiv _ _ _ (aL h) _, ← submatrix_mul_equiv _ _ _ (aL h) _, submatrix_diagonal_equiv, conjTranspose_submatrix]; rfl
  hop x y m k := by rw [← submatrix_mul_equiv _ _ _ (aL h) _, ← conjTranspose_submatrix, cOp_aL h ho, cOp_aL h ho]
  em O _ x := emb_aL h x O
/-- a bijection that respects two orders -/
lemma ord_eq {o : S → ℕ} {o' : S' → ℕ} (ho : Function.Injective o) (ho' : Function.Injective o') (c : S ≃ S') : ∃ h : S ≃ S', ∀ x y, o x < o y ↔ o' (h x) < o' (h y) := by
  have key : ∀ {T : Type} [Fintype T] [DecidableEq T] {p : T → ℕ} (hp : Function.Injective p), ∃ r : T ≃ Fin (Fintype.card T), ∀ x y, p x < p y ↔ r x < r y := fun {T} _ _ p hp => by
    let lt : LinearOrder T := LinearOrder.lift' p hp
    let r := (Fintype.orderIsoFinOfCardEq T rfl).symm
    exact ⟨r.toEquiv, fun x y => (r.lt_iff_lt (x := x) (y := y)).symm⟩
  obtain ⟨r, hr⟩ := key ho; obtain ⟨r', hr'⟩ := key ho'
  refine ⟨r.trans ((finCongr (Fintype.card_congr c)).trans r'.symm), fun x y => ?_⟩
  rw [hr, hr']; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
/-- **the ground energy depends on the graph only** -/
theorem gE_iso {D : Local} (hD : D.Good) {o : S → ℕ} {o' : S' → ℕ} (ho : Function.Injective o) (ho' : Function.Injective o') (c : S ≃ S') {I : Type} [Fintype I] (fs sn : I → S) (ε μ u γ : ℝ) :
    gE D o fs sn ε μ u γ = gE D o' (c ∘ fs) (c ∘ sn) ε μ u γ := by
  obtain ⟨h, hh⟩ := ord_eq ho ho' c
  obtain ⟨U, hU, -⟩ := exists_im o' ho' (h.symm.trans c)
  have a := (tp_re h hh).gK hD fs sn ε μ u γ
  have b := (tp_im hU).gK hD (h ∘ fs) (h ∘ sn) ε μ u γ
  have c1 : (h.symm.trans c) ∘ h ∘ fs = c ∘ fs := by funext e; simp
  have c2 : (h.symm.trans c) ∘ h ∘ sn = c ∘ sn := by funext e; simp
  rw [c1, c2] at b
  unfold gE; rw [← b, ← a, ← gs_sub (aL h)]
  -- unitary conjugation
  set A := (gK D o fs sn ε μ u γ).submatrix (aL h) (aL h)
  have iso : ∀ {V : Matrix (S' → Loc) (S' → Loc) ℂ}, Vᴴ * V = 1 → ∀ v, ‖act V v‖ = ‖v‖ := fun {V} hV v => by
    have : (Inner.inner ℂ (act V v) (act V v) : ℂ) = Inner.inner ℂ v v := by rw [inner_act_left, ← act_mul, hV, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have : ‖act V v‖^2 = ‖v‖^2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this
  have ev' : ∀ v, ev v (cj U A) = ev (act Uᴴ v) A := fun v => by unfold ev cj; rw [act_mul, act_mul, inner_act_left Uᴴ, conjTranspose_conjTranspose]
  unfold gs; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨act U v, by rw [iso hU.u2, hv], by rw [ev', ← act_mul, hU.u2, act_one]⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨act Uᴴ v, by rw [iso (by rw [conjTranspose_conjTranspose]; exact hU.u1), hv], by rw [ev']⟩
end inst
end FH.HX.Pm
#print axioms FH.HX.Pm.gE_iso
