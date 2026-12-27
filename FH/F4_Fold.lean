/-
FH.F4_Fold: the folded basis (A15) on every finite graph: the sum of all ordinary moves of a letter word (B.D2) over the bonds is `-2(H⊗1+1⊗H)` for the pure layer `H` (`HN nb`), and the bit count is the charge.
`fold_form`: a form bound for the two pure layers is a form bound for the letters. No axioms, no `sorry`.
-/
import FH.HX_TZH
import FH.HX_TM
import FH.Core
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.F4
open FH FH.HI FH.HR FH.HX FH.HX.Pm
variable {S : Type} [Fintype S] [DecidableEq S]
/-! ## Transport -/
abbrev B2 (S : Type) := (S → Bool) × (S → Bool)
def ThS : B2 S ≃ (S → V4) := ⟨fun s x => (s.1 x, s.2 x), fun s => (fun x => (s x).1, fun x => (s x).2), fun _ => rfl, fun _ => rfl⟩
def WS : Matrix (S → V4) (B2 S) ℂ := (prodEmb fun _ : S => uu).submatrix id ThS
lemma WS1 : WS (S := S) * (WS (S := S))ᴴ = 1 := by
  have h : (prodEmb fun _ : S => uu) * (prodEmb fun _ : S => uu)ᴴ = 1 := by
    rw [prodEmb_star, prodEmb_mul]; simp only [uu_u]; exact prodEmb_one
  unfold WS; rw [conjTranspose_submatrix, submatrix_mul_equiv, h]; rfl
lemma WS2 : (WS (S := S))ᴴ * WS (S := S) = 1 := by
  have h : (prodEmb fun _ : S => uu)ᴴ * (prodEmb fun _ : S => uu) = 1 := by
    refine mul_eq_one_comm.mp ?_; rw [prodEmb_star, prodEmb_mul]; simp only [uu_u]; exact prodEmb_one
  unfold WS; rw [conjTranspose_submatrix]
  have := submatrix_mul_equiv (prodEmb fun _ : S => uu)ᴴ (prodEmb fun _ : S => uu) (ThS (S := S)) (Equiv.refl _) ThS
  rw [h, submatrix_one_equiv] at this; exact this
def tS (X : Matrix (B2 S) (B2 S) ℂ) : Matrix (S → V4) (S → V4) ℂ := WS * X * WSᴴ
lemma tS_mul (X Y : Matrix (B2 S) (B2 S) ℂ) : tS (X * Y) = tS X * tS Y := by
  have h : (WS (S := S) * X) * ((WS (S := S))ᴴ * WS (S := S)) * (Y * (WS (S := S))ᴴ) = (WS (S := S) * X) * (Y * (WS (S := S))ᴴ) := by rw [WS2, Matrix.mul_one]
  unfold tS; simp only [Matrix.mul_assoc] at h ⊢; exact h.symm
lemma tS_add (X Y : Matrix (B2 S) (B2 S) ℂ) : tS (X + Y) = tS X + tS Y := by unfold tS; rw [Matrix.mul_add, Matrix.add_mul]
lemma tS_smul (c : ℂ) (X : Matrix (B2 S) (B2 S) ℂ) : tS (c • X) = c • tS X := by unfold tS; rw [Matrix.mul_smul, Matrix.smul_mul]
lemma tS_star (X : Matrix (B2 S) (B2 S) ℂ) : tS Xᴴ = (tS X)ᴴ := by unfold tS; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma tS_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (B2 S) (B2 S) ℂ) : tS (∑ i ∈ s, X i) = ∑ i ∈ s, tS (X i) := by unfold tS; rw [Matrix.mul_sum, Matrix.sum_mul]
lemma tS_zero : tS (0 : Matrix (B2 S) (B2 S) ℂ) = 0 := by unfold tS; rw [Matrix.mul_zero, Matrix.zero_mul]
/-- first and second layer -/
def y1 (X : Matrix (S → Bool) (S → Bool) ℂ) : Matrix (B2 S) (B2 S) ℂ := X ⊗ₖ (1 : Matrix (S → Bool) (S → Bool) ℂ)
def y2 (X : Matrix (S → Bool) (S → Bool) ℂ) : Matrix (B2 S) (B2 S) ℂ := (1 : Matrix (S → Bool) (S → Bool) ℂ) ⊗ₖ X
lemma y1_mul (X Y : Matrix (S → Bool) (S → Bool) ℂ) : y1 (X * Y) = y1 X * y1 Y := by unfold y1; rw [← mul_kronecker_mul, one_mul]
lemma y2_mul (X Y : Matrix (S → Bool) (S → Bool) ℂ) : y2 (X * Y) = y2 X * y2 Y := by unfold y2; rw [← mul_kronecker_mul, one_mul]
lemma y1_star (X : Matrix (S → Bool) (S → Bool) ℂ) : y1 Xᴴ = (y1 X)ᴴ := by unfold y1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma y2_star (X : Matrix (S → Bool) (S → Bool) ℂ) : y2 Xᴴ = (y2 X)ᴴ := by unfold y2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma y1_add (X Y : Matrix (S → Bool) (S → Bool) ℂ) : y1 (X + Y) = y1 X + y1 Y := add_kronecker ..
lemma y2_add (X Y : Matrix (S → Bool) (S → Bool) ℂ) : y2 (X + Y) = y2 X + y2 Y := kronecker_add ..
lemma y1_smul (c : ℂ) (X : Matrix (S → Bool) (S → Bool) ℂ) : y1 (c • X) = c • y1 X := smul_kronecker ..
lemma y2_smul (c : ℂ) (X : Matrix (S → Bool) (S → Bool) ℂ) : y2 (c • X) = c • y2 X := kronecker_smul ..
lemma y1_zero : y1 (0 : Matrix (S → Bool) (S → Bool) ℂ) = 0 := zero_kronecker ..
lemma y2_zero : y2 (0 : Matrix (S → Bool) (S → Bool) ℂ) = 0 := kronecker_zero ..
lemma y1_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (S → Bool) (S → Bool) ℂ) : y1 (∑ i ∈ s, X i) = ∑ i ∈ s, y1 (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [y1_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, y1_add, ih]
lemma y2_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (S → Bool) (S → Bool) ℂ) : y2 (∑ i ∈ s, X i) = ∑ i ∈ s, y2 (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [y2_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, y2_add, ih]
lemma y1_e (x : S) : y1 (bg x) = (emb x aa1).submatrix ThS ThS := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  unfold y1; rw [kroneckerMap_apply, submatrix_apply]; unfold bg; rw [emb_ap, emb_ap, one_apply]
  show _ = if ∀ y, y ≠ x → (s y, s' y) = (t y, t' y) then (if s x = false ∧ t x = true ∧ s' x = t' x then (1:ℂ) else 0) else 0
  unfold sm
  by_cases h' : s' = t'
  · subst h'; simp
  · rw [if_neg h', mul_zero]; symm
    by_cases h : ∀ y, y ≠ x → (s y, s' y) = (t y, t' y)
    · rw [if_pos h, if_neg]; rintro ⟨_, _, e⟩; apply h'; funext y; by_cases hy : y = x
      · rw [hy]; exact e
      · exact congrArg Prod.snd (h y hy)
    · rw [if_neg h]
lemma y2_e (x : S) : y2 (bg x) = (emb x aa2).submatrix ThS ThS := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  unfold y2; rw [kroneckerMap_apply, submatrix_apply]; unfold bg; rw [emb_ap, emb_ap, one_apply]
  show _ = if ∀ y, y ≠ x → (s y, s' y) = (t y, t' y) then (if s' x = false ∧ t' x = true ∧ s x = t x then (1:ℂ) else 0) else 0
  unfold sm
  by_cases h' : s = t
  · subst h'; simp
  · rw [if_neg h', zero_mul]; symm
    by_cases h : ∀ y, y ≠ x → (s y, s' y) = (t y, t' y)
    · rw [if_pos h, if_neg]; rintro ⟨_, _, e⟩; apply h'; funext y; by_cases hy : y = x
      · rw [hy]; exact e
      · exact congrArg Prod.fst (h y hy)
    · rw [if_neg h]
lemma eU' (x : S) {A B : Matrix V4 V4 ℂ} (h : Pm.uu * A = B * Pm.uu) : (prodEmb fun _ : S => Pm.uu) * emb x A = emb x B * prodEmb fun _ : S => Pm.uu := by
  unfold emb; rw [prodEmb_mul, prodEmb_mul]; congr 1; funext y; split_ifs
  · exact h
  · rw [mul_one, one_mul]
lemma tS_emb (x : S) {A B : Matrix V4 V4 ℂ} (h : Pm.uu * A = B * Pm.uu) : tS ((emb x A).submatrix ThS ThS) = emb x B := by
  have e : WS * (emb x A).submatrix ThS ThS = emb x B * WS := by
    unfold WS; rw [submatrix_mul_equiv, eU' x h]
    rfl
  unfold tS; rw [e, Matrix.mul_assoc, WS1, Matrix.mul_one]
lemma t1 (x : S) : tS (y1 (bg x)) = sg2 • (emb x pp + Complex.I • emb x rr') := by
  rw [y1_e, tS_emb x uu_1, emb_smul, emb_add, emb_smul]
lemma t2 (x : S) : tS (y2 (bg x)) = sg2 • (emb x pp - Complex.I • emb x rr') := by
  rw [y2_e, tS_emb x uu_2, emb_smul, sub_eq_add_neg, ← neg_smul, emb_add, emb_smul, neg_smul, ← sub_eq_add_neg]
lemma sgS (A B : Matrix (S → V4) (S → V4) ℂ) : (sg2 • A)ᴴ * (sg2 • B) = (1/2:ℂ) • (Aᴴ * B) := by
  rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, sg2_c, sg2_sq]
/-- `b₁ₓ†b₁ᵧ + b₂ₓ†b₂ᵧ` in the folded basis -/
lemma t_hop (x y : S) : tS (y1 ((bg x)ᴴ * bg y) + y2 ((bg x)ᴴ * bg y)) = emb x ppᴴ * emb y pp + emb x rr'ᴴ * emb y rr' := by
  rw [y1_mul, y2_mul, y1_star, y2_star, tS_add, tS_mul, tS_mul, tS_star, tS_star, t1, t1, t2, t2, sgS, sgS, ← smul_add, ← emb_star, ← emb_star]
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
/-! ## Entries -/
/-- letter of a folded label -/
def tl4 : V4 → Letter | (false,false) => .e | (true,true) => .d | (true,false) => .c | (false,true) => .s
def lt4 : Letter → V4 | .e => (false,false) | .d => (true,true) | .c => (true,false) | .s => (false,true)
def eL : Letter ≃ V4 := ⟨lt4, tl4, fun a => by cases a <;> rfl, fun a => by rcases a with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩
/-- the words agree off `x` and `y` -/
def Agr {V : Type} (x y : S) (s t : S → V) : Prop := ∀ z, z ≠ x → z ≠ y → s z = t z
open Classical in
lemma emb2 {x y : S} (hxy : x ≠ y) (A B : Matrix V4 V4 ℂ) (s t : S → V4) : (emb x A * emb y B : Matrix (S → V4) (S → V4) ℂ) s t = if Agr x y s t then A (s x) (t x) * B (s y) (t y) else 0 := by
  rw [mul_apply, Finset.sum_eq_single (Function.update s x (t x))]
  · rw [emb_ap, emb_ap, if_pos (fun z hz => by rw [Function.update_of_ne hz]), Function.update_self, Function.update_of_ne hxy.symm]
    by_cases h : Agr x y s t
    · rw [if_pos h, if_pos]
      intro z hz; by_cases hx : z = x
      · rw [hx, Function.update_self]
      · rw [Function.update_of_ne hx]; exact h z hx hz
    · rw [if_neg h, if_neg, mul_zero]
      intro h'; apply h; intro z hx hy; have := h' z hy; rwa [Function.update_of_ne hx] at this
  · intro u _ hu
    rw [emb_ap, emb_ap]
    by_cases h1 : ∀ z, z ≠ x → s z = u z
    · by_cases h2 : ∀ z, z ≠ y → u z = t z
      · exact absurd (by
          funext z; by_cases hx : z = x
          · rw [hx, Function.update_self]; exact h2 x hxy
          · rw [Function.update_of_ne hx]; exact (h1 z hx).symm) hu
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
def pn (s t : V4) : ℕ := if (s = (false,false) ∧ t = (true,false)) ∨ (s = (true,false) ∧ t = (true,true)) then 1 else 0
def rn (s t : V4) : ℕ := if (s = (false,false) ∧ t = (false,true)) ∨ (s = (false,true) ∧ t = (true,true)) then 1 else 0
lemma pp_n (s t) : pp s t = (pn s t : ℂ) := by unfold pp pn; split_ifs <;> simp
lemma rr_n (s t) : rr' s t = (rn s t : ℂ) := by unfold rr' rn; split_ifs <;> simp
/-- the table of the ordinary moves -/
theorem mv_tab : ∀ a b a' b' : V4, pn a' a * pn b b' + rn a' a * rn b b' + (pn b' b * pn a a' + rn b' b * rn a a') = if ordMove (tl4 a) (tl4 b) (tl4 a') (tl4 b') = true then 1 else 0 := by decide
theorem n_tab : ∀ a b : V4, (∑ u, pn u a * pn u b) + (∑ u, rn u a * rn u b) = if a = b then (tl4 a).n.toNat else 0 := by decide
open Classical in
/-- moves of the bond `x,y` -/
def Mb (x y : S) (s t : S → Letter) : ℝ := if Agr x y s t ∧ ordMove (s x) (s y) (t x) (t y) = true then 1 else 0
/-- letters to labels -/
def eW : (S → Letter) ≃ (S → V4) := Equiv.arrowCongr (Equiv.refl S) eL
lemma tl_eW (s : S → Letter) (x : S) : tl4 (eW s x) = s x := eL.symm_apply_apply (s x)
lemma t_bond {x y : S} (hxy : x ≠ y) (s t : S → Letter) : tS (y1 (XX x y) + y2 (XX x y)) (eW s) (eW t) = (Mb x y s t : ℂ) := by
  have e : y1 (XX x y) + y2 (XX x y) = (y1 ((bg x)ᴴ * bg y) + y2 ((bg x)ᴴ * bg y)) + (y1 ((bg y)ᴴ * bg x) + y2 ((bg y)ᴴ * bg x)) := by unfold XX; rw [y1_add, y2_add]; abel
  rw [e, tS_add, t_hop, t_hop, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, emb2 hxy, emb2 hxy, emb2 hxy.symm, emb2 hxy.symm]
  have a1 : Agr x y (eW s) (eW t) ↔ Agr x y s t := forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => eL.injective.eq_iff
  have a2 : Agr y x (eW s) (eW t) ↔ Agr x y s t := by rw [← a1]; exact forall_congr' fun z => ⟨fun h p q => h q p, fun h p q => h q p⟩
  unfold Mb
  by_cases h : Agr x y s t
  · rw [if_pos (a1.2 h), if_pos (a1.2 h), if_pos (a2.2 h), if_pos (a2.2 h)]
    have k := mv_tab (eW s x) (eW s y) (eW t x) (eW t y)
    rw [tl_eW, tl_eW, tl_eW, tl_eW] at k
    simp only [conjTranspose_apply, pp_n, rr_n, Complex.star_def, Complex.conj_natCast]
    have k' : (((pn (eW t x) (eW s x) * pn (eW s y) (eW t y) + rn (eW t x) (eW s x) * rn (eW s y) (eW t y) + (pn (eW t y) (eW s y) * pn (eW s x) (eW t x) + rn (eW t y) (eW s y) * rn (eW s x) (eW t x)) : ℕ)) : ℂ) = _ := congrArg (fun n : ℕ => (n : ℂ)) k
    push_cast at k'; rw [k']
    by_cases o : ordMove (s x) (s y) (t x) (t y) = true
    · rw [if_pos o, if_pos ⟨h, o⟩]; simp
    · rw [if_neg o, if_neg fun h => o h.2]; simp
  · rw [if_neg fun k => h (a1.1 k), if_neg fun k => h (a1.1 k), if_neg fun k => h (a2.1 k), if_neg fun k => h (a2.1 k), if_neg fun k => h k.1]; simp
/-- bit count of a word -/
def cW (s : S → Letter) : ℝ := ∑ x, ((s x).n : ℝ)
lemma t_occ (s t : S → Letter) : tS (y1 (nG S) + y2 (nG S)) (eW s) (eW t) = ((if s = t then cW s else 0 : ℝ) : ℂ) := by
  have e : y1 (nG S) + y2 (nG S) = ∑ x : S, (y1 ((bg x)ᴴ * bg x) + y2 ((bg x)ᴴ * bg x)) := by unfold nG; rw [y1_sum, y2_sum, Finset.sum_add_distrib]
  rw [e, tS_sum, Matrix.sum_apply]
  have k : ∀ x : S, tS (y1 ((bg x)ᴴ * bg x) + y2 ((bg x)ᴴ * bg x)) (eW s) (eW t) = ((if s = t then ((s x).n : ℝ) else 0 : ℝ) : ℂ) := fun x => by
    rw [t_hop, emb_mul, emb_mul, ← emb_add, emb_ap]
    by_cases h : s = t
    · subst h
      rw [if_pos fun _ _ => rfl, if_pos rfl, Matrix.add_apply, mul_apply, mul_apply]
      simp only [conjTranspose_apply, pp_n, rr_n, Complex.star_def, Complex.conj_natCast]
      have k := n_tab (eW s x) (eW s x)
      rw [if_pos rfl, tl_eW] at k
      have k' := congrArg (fun n : ℕ => (n : ℂ)) k
      push_cast at k'; rw [k']
      have : ((s x).n.toNat : ℤ) = (s x).n := Int.toNat_of_nonneg (by cases s x <;> decide)
      have q := congrArg (fun z : ℤ => (z : ℂ)) this
      push_cast at q ⊢; exact q
    · rw [if_neg h]
      by_cases a : ∀ y, y ≠ x → eW s y = eW t y
      · rw [if_pos a, Matrix.add_apply, mul_apply, mul_apply]
        simp only [conjTranspose_apply, pp_n, rr_n, Complex.star_def, Complex.conj_natCast]
        have ne : eW s x ≠ eW t x := fun q => h (by funext y; by_cases hy : y = x; exacts [by rw [hy]; exact eL.injective q, eL.injective (a y hy)])
        have k := n_tab (eW s x) (eW t x)
        rw [if_neg ne] at k
        have k' := congrArg (fun n : ℕ => (n : ℂ)) k
        push_cast at k'; rw [k']; simp
      · rw [if_neg a]; simp
  simp only [k]
  by_cases h : s = t
  · simp only [if_pos h]; unfold cW; push_cast; rfl
  · simp only [if_neg h]; simp
/-! ## The form -/
lemma ev_d {n : Type} [Fintype n] [DecidableEq n] (v : Vec n) (A : Matrix n n ℂ) : ev v A = star (fun i => v i) ⬝ᵥ (A *ᵥ fun i => v i) := by
  unfold ev; rw [PiLp.inner_apply]; unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, act_apply, mul_comm]; rfl
/-- the form of the two pure layers with the charge term is at most `Kk` -/
def H2f (nb : S → Bool → Option S) (v Kk : ℝ) : Prop := ∀ φ : Vec (B2 S), (ev φ ((v:ℂ) • (y1 (nG S) + y2 (nG S)) - (y1 (HN nb) + y2 (HN nb)))).re ≤ Kk * ‖φ‖^2
/-- the bond term of a graph -/
def bt (nb : S → Bool → Option S) (p : S × Bool) (F : (S → Letter) → ℝ) : ℝ := match nb p.1 p.2 with | some y => ∑ s, ∑ t, Mb p.1 y s t * F s * F t | none => 0
/-- **the letters inherit the bound** -/
theorem fold_form {nb : S → Bool → Option S} (hnb : ∀ x j y, nb x j = some y → x ≠ y) {v Kk : ℝ} (h : H2f nb v Kk) (F : (S → Letter) → ℝ) :
    v * ∑ s, cW s * F s ^ 2 + 1/2 * ∑ p, bt nb p F ≤ Kk * ∑ s, F s ^ 2 := by
  let f : (S → V4) → ℂ := fun s => (F (eW.symm s) : ℂ)
  let φ : Vec (B2 S) := WithLp.toLp 2 ((WS (S := S))ᴴ *ᵥ f)
  have key : ∀ A : Matrix (B2 S) (B2 S) ℂ, ev φ A = ∑ s, ∑ t, (F s : ℂ) * tS A (eW s) (eW t) * (F t : ℂ) := fun A => by
    rw [ev_d]
    show star ((WS (S := S))ᴴ *ᵥ f) ⬝ᵥ (A *ᵥ ((WS (S := S))ᴴ *ᵥ f)) = _
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    show star f ⬝ᵥ (tS A *ᵥ f) = _
    unfold dotProduct mulVec dotProduct
    rw [← Equiv.sum_comp eW]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Equiv.sum_comp eW, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    simp only [f, Pi.star_apply, Equiv.symm_apply_apply, Complex.star_def, Complex.conj_ofReal]; ring
  have nφ : ‖φ‖ ^ 2 = ∑ s, F s ^ 2 := by
    have h1 := key 1
    rw [ev_1o] at h1
    have : tS (1 : Matrix (B2 S) (B2 S) ℂ) = 1 := by unfold tS; rw [Matrix.mul_one, WS1]
    rw [this] at h1
    have h2 : ∀ s : S → Letter, ∑ t, (F s : ℂ) * (1 : Matrix (S → V4) (S → V4) ℂ) (eW s) (eW t) * (F t : ℂ) = ((F s ^ 2 : ℝ) : ℂ) := fun s => by
      rw [Finset.sum_eq_single s (fun t _ ht => by rw [one_apply_ne fun q => ht (eW.injective q).symm]; ring) (by simp), one_apply_eq]; push_cast; ring
    rw [Finset.sum_congr rfl fun s _ => h2 s, ← Complex.ofReal_sum] at h1
    exact Complex.ofReal_injective h1
  have a1 : (ev φ (y1 (nG S) + y2 (nG S))).re = ∑ s, cW s * F s ^ 2 := by
    rw [key]
    have : ∀ s : S → Letter, ∑ t, (F s : ℂ) * tS (y1 (nG S) + y2 (nG S)) (eW s) (eW t) * (F t : ℂ) = ((cW s * F s ^ 2 : ℝ) : ℂ) := fun s => by
      rw [Finset.sum_eq_single s (fun t _ ht => by rw [t_occ, if_neg (Ne.symm ht)]; simp) (by simp), t_occ, if_pos rfl]; push_cast; ring
    rw [Finset.sum_congr rfl fun s _ => this s, ← Complex.ofReal_sum, Complex.ofReal_re]
  have a2 : (ev φ (y1 (HN nb) + y2 (HN nb))).re = -(1/2 * ∑ p, bt nb p F) := by
    have e : y1 (HN nb) + y2 (HN nb) = (-(1/2:ℂ)) • ∑ p : S × Bool, (match nb p.1 p.2 with | some y => y1 (XX p.1 y) + y2 (XX p.1 y) | none => 0) := by
      unfold HN; rw [y1_smul, y2_smul, y1_sum, y2_sum, ← smul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      cases nb p.1 p.2 with
      | none => dsimp only; rw [y1_zero, y2_zero, add_zero]
      | some y => rfl
    rw [e, ev_smul', ev_sum']
    have q : ∀ p : S × Bool, ev φ (match nb p.1 p.2 with | some y => y1 (XX p.1 y) + y2 (XX p.1 y) | none => 0) = (bt nb p F : ℂ) := fun p => by
      unfold bt
      cases hp : nb p.1 p.2 with
      | none => dsimp only; rw [key, tS_zero]; simp
      | some y =>
        dsimp only; rw [key]; push_cast
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [t_bond (hnb _ _ _ hp)]; ring
    rw [Finset.sum_congr rfl fun p _ => q p, ← Complex.ofReal_sum, show (-(1/2:ℂ)) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have := h φ
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, Pm.ev_add', ev_smul', ev_smul', Complex.add_re, Complex.re_ofReal_mul, neg_one_mul, Complex.neg_re, a1, a2, nφ] at this
  linarith
end FH.F4
#print axioms FH.F4.fold_form
