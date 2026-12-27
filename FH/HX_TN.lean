/-
FH.HX_TN: Lemma G.2 for the pure model on complex matrices: `fold_dom` (entrywise domination in the folded basis (A15)), `Hz_pure` ((a), (H1)), `chi_pure` ((G4)).
-/
import FH.HX_TM
import FH.HX_TK
import FH.HX_SC

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section fold
variable {L : ℕ} [NeZero L]
abbrev T4 (L : ℕ) := HI.Site L → V4
def Th : Spin L × Spin L ≃ T4 L := ⟨fun s x => (s.1 x, s.2 x), fun s => (fun x => (s x).1, fun x => (s x).2), fun _ => rfl, fun _ => rfl⟩
def Wf : Matrix (T4 L) (Spin L × Spin L) ℂ := (prodEmb fun _ : HI.Site L => uu).submatrix id Th
lemma Wf1 : Wf (L := L) * (Wf (L := L))ᴴ = 1 := by
  have h : (prodEmb fun _ : HI.Site L => uu) * (prodEmb fun _ : HI.Site L => uu)ᴴ = 1 := by
    rw [prodEmb_star, prodEmb_mul]; simp only [uu_u]; exact prodEmb_one
  unfold Wf; rw [conjTranspose_submatrix, submatrix_mul_equiv, h]; rfl
lemma Wf2 : (Wf (L := L))ᴴ * Wf (L := L) = 1 := by
  have h : (prodEmb fun _ : HI.Site L => uu)ᴴ * (prodEmb fun _ : HI.Site L => uu) = 1 := by
    refine mul_eq_one_comm.mp ?_; rw [prodEmb_star, prodEmb_mul]; simp only [uu_u]; exact prodEmb_one
  unfold Wf; rw [conjTranspose_submatrix]
  have := submatrix_mul_equiv (prodEmb fun _ : HI.Site L => uu)ᴴ (prodEmb fun _ : HI.Site L => uu) (Th (L := L)) (Equiv.refl _) Th
  rw [h, submatrix_one_equiv] at this; exact this
/-- transport to the folded basis -/
def tw (X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : Matrix (T4 L) (T4 L) ℂ := Wf * X * Wfᴴ
lemma tw_W (X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : Wf * X = tw X * Wf := by unfold tw; rw [Matrix.mul_assoc, Wf2, Matrix.mul_one]
lemma tw_mul (X Y : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw (X * Y) = tw X * tw Y := by
  have h : (Wf (L := L) * X) * ((Wf (L := L))ᴴ * Wf (L := L)) * (Y * (Wf (L := L))ᴴ) = (Wf (L := L) * X) * (Y * (Wf (L := L))ᴴ) := by rw [Wf2, Matrix.mul_one]
  unfold tw; simp only [Matrix.mul_assoc] at h ⊢; exact h.symm
lemma tw_add (X Y : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw (X + Y) = tw X + tw Y := by unfold tw; rw [Matrix.mul_add, Matrix.add_mul]
lemma tw_sub (X Y : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw (X - Y) = tw X - tw Y := by unfold tw; rw [Matrix.mul_sub, Matrix.sub_mul]
lemma tw_smul (c : ℂ) (X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw (c • X) = c • tw X := by unfold tw; rw [Matrix.mul_smul, Matrix.smul_mul]
lemma tw_star (X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw Xᴴ = (tw X)ᴴ := by unfold tw; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma tw_one : tw (1 : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) = 1 := by unfold tw; rw [Matrix.mul_one, Wf1]
lemma tw_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : tw (∑ i ∈ s, X i) = ∑ i ∈ s, tw (X i) := by unfold tw; rw [Matrix.mul_sum, Matrix.sum_mul]
lemma tw_h {X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ} (h : Herm X) : Herm (tw X) := by unfold Herm; rw [← tw_star, show Xᴴ = X from h]
lemma pf_tw4 {X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ} (h : Herm X) (β : ℝ) : pf β (tw X) = pf β X := pf_tw Wf2 Wf1 h (tw_h h) (tw_W X) β

def Mp (x : HI.Site L) : Matrix (T4 L) (T4 L) ℝ := fun s t => if ∀ y, y ≠ x → s y = t y then (if (s x = (false,false) ∧ t x = (true,false)) ∨ (s x = (true,false) ∧ t x = (true,true)) then 1 else 0) else 0
def Mr (x : HI.Site L) : Matrix (T4 L) (T4 L) ℝ := fun s t => if ∀ y, y ≠ x → s y = t y then (if (s x = (false,false) ∧ t x = (false,true)) ∨ (s x = (false,true) ∧ t x = (true,true)) then 1 else 0) else 0
lemma Mp_e (x : HI.Site L) : emb x pp = cx (Mp x) := by ext s t; rw [emb_ap, cx_ap]; unfold Mp pp; split_ifs <;> simp
lemma Mr_e (x : HI.Site L) : emb x rr' = cx (Mr x) := by ext s t; rw [emb_ap, cx_ap]; unfold Mr rr'; split_ifs <;> simp
lemma Mp0 (x : HI.Site L) (s t) : 0 ≤ Mp x s t := by unfold Mp; split_ifs <;> norm_num
lemma Mr0 (x : HI.Site L) (s t) : 0 ≤ Mr x s t := by unfold Mr; split_ifs <;> norm_num
lemma l1_e (x : HI.Site L) : l1 (bS L x) = (emb x aa1).submatrix Th Th := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  unfold l1; rw [kroneckerMap_apply, submatrix_apply]; unfold bS; rw [emb_ap, emb_ap, one_apply]
  show _ = if ∀ y, y ≠ x → (s y, s' y) = (t y, t' y) then (if s x = false ∧ t x = true ∧ s' x = t' x then (1:ℂ) else 0) else 0
  by_cases h' : s' = t'
  · subst h'; simp
  · rw [if_neg h', mul_zero]; symm
    by_cases h : ∀ y, y ≠ x → (s y, s' y) = (t y, t' y)
    · rw [if_pos h, if_neg]; rintro ⟨_, _, e⟩; apply h'; funext y; by_cases hy : y = x
      · rw [hy]; exact e
      · exact congrArg Prod.snd (h y hy)
    · rw [if_neg h]
lemma l2_e (x : HI.Site L) : l2 (bS L x) = (emb x aa2).submatrix Th Th := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  unfold l2; rw [kroneckerMap_apply, submatrix_apply]; unfold bS; rw [emb_ap, emb_ap, one_apply]
  show _ = if ∀ y, y ≠ x → (s y, s' y) = (t y, t' y) then (if s' x = false ∧ t' x = true ∧ s x = t x then (1:ℂ) else 0) else 0
  by_cases h' : s = t
  · subst h'; simp
  · rw [if_neg h', zero_mul]; symm
    by_cases h : ∀ y, y ≠ x → (s y, s' y) = (t y, t' y)
    · rw [if_pos h, if_neg]; rintro ⟨_, _, e⟩; apply h'; funext y; by_cases hy : y = x
      · rw [hy]; exact e
      · exact congrArg Prod.fst (h y hy)
    · rw [if_neg h]
lemma emb_U (x : HI.Site L) {A B : Matrix V4 V4 ℂ} (h : uu * A = B * uu) : (prodEmb fun _ : HI.Site L => uu) * emb x A = emb x B * prodEmb fun _ : HI.Site L => uu := by
  unfold emb; rw [prodEmb_mul, prodEmb_mul]; congr 1; funext y; split_ifs
  · exact h
  · rw [mul_one, one_mul]
lemma tw_emb (x : HI.Site L) {A B : Matrix V4 V4 ℂ} (h : uu * A = B * uu) : tw ((emb x A).submatrix Th Th) = emb x B := by
  have e : Wf * (emb x A).submatrix Th Th = emb x B * Wf := by
    unfold Wf; rw [submatrix_mul_equiv, emb_U x h]
    rfl
  unfold tw; rw [e, Matrix.mul_assoc, Wf1, Matrix.mul_one]
lemma tw1 (x : HI.Site L) : tw (l1 (bS L x)) = sg2 • (cx (Mp x) + Complex.I • cx (Mr x)) := by
  rw [l1_e, tw_emb x uu_1, emb_smul, emb_add, emb_smul, Mp_e, Mr_e]
lemma tw2 (x : HI.Site L) : tw (l2 (bS L x)) = sg2 • (cx (Mp x) - Complex.I • cx (Mr x)) := by
  rw [l2_e, tw_emb x uu_2, emb_smul, sub_eq_add_neg, ← neg_smul, emb_add, emb_smul, Mp_e, Mr_e, neg_smul, ← sub_eq_add_neg]
/-- the two moves on an edge -/
def Xe (e : Link L) : Matrix (T4 L) (T4 L) ℝ := (Mp e.fst)ᵀ * Mp e.snd
def Ze (e : Link L) : Matrix (T4 L) (T4 L) ℝ := (Mr e.fst)ᵀ * Mr e.snd
lemma Xe0 (e : Link L) (s t) : 0 ≤ Xe e s t := by unfold Xe; rw [mul_apply]; exact Finset.sum_nonneg fun u _ => mul_nonneg (Mp0 _ _ _) (Mp0 _ _ _)
lemma Ze0 (e : Link L) (s t) : 0 ≤ Ze e s t := by unfold Ze; rw [mul_apply]; exact Finset.sum_nonneg fun u _ => mul_nonneg (Mr0 _ _ _) (Mr0 _ _ _)
/-- `b_{1z}†b_{1z'} + b_{2z}†b_{2z'} + h.c.` -/
def Ko (e : Link L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ :=
  (l1 (bS L e.fst))ᴴ * l1 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l2 (bS L e.snd) + ((l1 (bS L e.fst))ᴴ * l1 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l2 (bS L e.snd))ᴴ
lemma sgs (A B : Matrix (T4 L) (T4 L) ℂ) : (sg2 • A)ᴴ * (sg2 • B) = (1/2:ℂ) • (Aᴴ * B) := by
  rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, sg2_c, sg2_sq]
lemma tw_Ko (e : Link L) : tw (Ko e) = cx (Xe e) + cx (Ze e) + (cx (Xe e) + cx (Ze e))ᴴ := by
  have h : tw ((l1 (bS L e.fst))ᴴ * l1 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l2 (bS L e.snd)) = cx (Xe e) + cx (Ze e) := by
    rw [tw_add, tw_mul, tw_mul, tw_star, tw_star, tw1, tw1, tw2, tw2, sgs, sgs, ← smul_add]
    unfold Xe Ze; rw [cx_mul, cx_mul, cx_T, cx_T]
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
    match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
  unfold Ko; rw [tw_add, tw_star, h]
lemma tw_Je (e : Link L) : tw (Je (bS L) e) = Complex.I • (cx (Xe e) - cx (Ze e) - (cx (Xe e) - cx (Ze e))ᴴ) := by
  have h : tw ((l1 (bS L e.fst))ᴴ * l2 (bS L e.snd) + (l2 (bS L e.fst))ᴴ * l1 (bS L e.snd)) = cx (Xe e) - cx (Ze e) := by
    rw [tw_add, tw_mul, tw_mul, tw_star, tw_star, tw1, tw1, tw2, tw2, sgs, sgs, ← smul_add]
    unfold Xe Ze; rw [cx_mul, cx_mul, cx_T, cx_T]
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
    match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
  unfold Je; simp only []; rw [tw_smul, tw_sub, tw_star, h]
/-- occupation of both layers -/
def n2 (x : HI.Site L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := l1 (nx x) + l2 (nx x)
def nv (x : HI.Site L) (s : T4 L) : ℝ := (if (s x).1 then 1 else 0) + (if (s x).2 then 1 else 0)
lemma n2_d (x : HI.Site L) : n2 x = diagonal fun s : Spin L × Spin L => ((nv x (Th s) : ℝ):ℂ) := by
  have h : (nx x : SOp L) = diagonal fun s : Spin L => if s x = true then (1:ℂ) else 0 := by
    ext s t; unfold nx bS; rw [emb_star, emb_mul, emb_ap, mul_apply, Fintype.sum_bool]; simp only [conjTranspose_apply]
    by_cases e : s = t
    · subst e; rw [diagonal_apply_eq, if_pos (fun _ _ => rfl)]; cases s x <;> simp
    · rw [diagonal_apply_ne _ e]
      by_cases k : ∀ y, y ≠ x → s y = t y
      · rw [if_pos k]; have : s x ≠ t x := fun q => e (by funext y; by_cases hy : y = x; exacts [by rw [hy]; exact q, k y hy])
        cases h1 : s x <;> cases h2 : t x <;> simp_all
      · rw [if_neg k]
  unfold n2 l1 l2; rw [h]; ext ⟨s, s'⟩ ⟨t, t'⟩
  rw [Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
  unfold nv Th; simp only [diagonal_apply, one_apply, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : s = t <;> by_cases h2 : s' = t' <;> simp [h1, h2]
  split_ifs <;> simp
lemma tw_nx (x : HI.Site L) : tw (n2 x) = cx ((Mp x)ᵀ * Mp x + (Mr x)ᵀ * Mr x) := by
  unfold n2 nx
  have a : l1 ((bS L x)ᴴ * bS L x) = (l1 (bS L x))ᴴ * l1 (bS L x) := by unfold l1; rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul]
  have b : l2 ((bS L x)ᴴ * bS L x) = (l2 (bS L x))ᴴ * l2 (bS L x) := by unfold l2; rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, one_mul]
  rw [a, b, tw_add, tw_mul, tw_mul, tw_star, tw_star, tw1, tw2, sgs, sgs, ← smul_add, cx_add, cx_mul, cx_mul, cx_T, cx_T]
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
lemma nv_f (x : HI.Site L) : (Mp x)ᵀ * Mp x + (Mr x)ᵀ * Mr x = diagonal (nv x) := by
  have loc : ppᴴ * pp + rr'ᴴ * rr' = diagonal fun a : V4 => ((((if a.1 then 1 else 0) + (if a.2 then 1 else 0) : ℝ)):ℂ) := by
    ext ⟨a, b⟩ ⟨c, d⟩; rw [Matrix.add_apply, mul_apply, mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, conjTranspose_apply]
    cases a <;> cases b <;> cases c <;> cases d <;> simp [pp, rr']
  apply cx_inj; rw [cx_add, cx_mul, cx_mul, cx_T, cx_T, ← Mp_e, ← Mr_e, emb_star, emb_star, emb_mul, emb_mul, ← emb_add, loc]
  ext s t; rw [emb_ap, cx_ap]; by_cases e : s = t
  · subst e; rw [if_pos (fun _ _ => rfl), diagonal_apply_eq, diagonal_apply_eq]; rfl
  · rw [diagonal_apply_ne _ e]
    by_cases k : ∀ y, y ≠ x → s y = t y
    · rw [if_pos k, diagonal_apply_ne _ (fun q => e (by funext y; by_cases hy : y = x; exacts [by rw [hy]; exact q, k y hy]))]; simp
    · rw [if_neg k]; simp
lemma tw_n (x : HI.Site L) : tw (n2 x) = cx (diagonal (nv x)) := by rw [tw_nx, nv_f]

/-! ## Domination -/
/-- `W_e = ∑_x f_{ex} (n_{1x}+n_{2x}) - d_e` -/
def We (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := ∑ x, (f e x : ℂ) • n2 x - (d e : ℂ) • 1
/-- `F = ½ ∑_e {W_e, J_e}` -/
def Fe (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := (1/2:ℂ) • ∑ e : Link L, (We f d e * Je (bS L) e + Je (bS L) e * We f d e)
/-- entries `(𝒦_e)_{ab} W̄²` -/
def Oe (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ :=
  We f d e * Ko e * We f d e + (1/4:ℂ) • brk (We f d e) (brk (We f d e) (Ko e))
def we (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) (s : T4 L) : ℝ := ∑ x, f e x * nv x s - d e
variable (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
lemma tw_We (e : Link L) : tw (We f d e) = diagonal fun s => ((we f d e s : ℝ) : ℂ) := by
  unfold We; rw [tw_sub, tw_sum, tw_smul, tw_one]
  have : ∀ x, tw ((f e x : ℂ) • n2 x) = diagonal fun s => ((f e x * nv x s : ℝ):ℂ) := fun x => by
    rw [tw_smul, tw_n]; ext s t; rw [Matrix.smul_apply, cx_ap]; by_cases h : s = t
    · subst h; rw [diagonal_apply_eq, diagonal_apply_eq]; push_cast; rfl
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h]; simp
  simp only [this]; ext s t; rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]; by_cases h : s = t
  · subst h; simp only [diagonal_apply_eq, one_apply_eq]; unfold we; push_cast; simp
  · simp [h]
/-- the entries of the moves -/
def ke (e : Link L) (s t : T4 L) : ℝ := Xe e s t + Ze e s t + Xe e t s + Ze e t s
lemma ke0 (e : Link L) (s t) : 0 ≤ ke e s t := by unfold ke; have := Xe0 e s t; have := Ze0 e s t; have := Xe0 e t s; have := Ze0 e t s; linarith
lemma tw_Ko' (e : Link L) (s t) : tw (Ko e) s t = (ke e s t : ℂ) := by
  rw [tw_Ko]; unfold ke; simp only [Matrix.add_apply, conjTranspose_apply, cx_ap, Complex.star_def, map_add, Complex.conj_ofReal]; push_cast; ring
lemma tw_Oe (e : Link L) (s t) : tw (Oe f d e) s t = ((ke e s t * ((we f d e s + we f d e t)/2)^2 : ℝ):ℂ) := by
  unfold Oe brk; rw [tw_add, tw_smul, tw_mul, tw_mul, tw_sub, tw_mul, tw_mul, tw_sub, tw_mul, tw_mul, tw_We]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, tw_Ko', smul_eq_mul]; push_cast; ring
lemma tw_Fe (s t) : tw (Fe f d) s t = ∑ e, (((we f d e s + we f d e t)/2 : ℝ):ℂ) * (Complex.I * ((Xe e s t - Ze e s t - (Xe e t s - Ze e t s) : ℝ):ℂ)) := by
  unfold Fe; rw [tw_smul, tw_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tw_add, tw_mul, tw_mul, tw_We, tw_Je]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, cx_ap, Complex.star_def, map_sub, Complex.conj_ofReal, smul_eq_mul]; push_cast; ring
lemma l1_add (A B : SOp L) : l1 (A + B) = l1 A + l1 B := by unfold l1; exact add_kronecker _ _ _
lemma l2_add (A B : SOp L) : l2 (A + B) = l2 A + l2 B := by unfold l2; exact kronecker_add _ _ _
lemma l1_smul (c : ℂ) (A : SOp L) : l1 (c • A) = c • l1 A := by unfold l1; exact smul_kronecker _ _ _
lemma l2_smul (c : ℂ) (A : SOp L) : l2 (c • A) = c • l2 A := by unfold l2; exact kronecker_smul _ _ _
lemma l1_mul (A B : SOp L) : l1 (A * B) = l1 A * l1 B := by unfold l1; rw [← mul_kronecker_mul, one_mul]
lemma l2_mul (A B : SOp L) : l2 (A * B) = l2 A * l2 B := by unfold l2; rw [← mul_kronecker_mul, one_mul]
lemma l1_star (A : SOp L) : l1 Aᴴ = (l1 A)ᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l2_star (A : SOp L) : l2 Aᴴ = (l2 A)ᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l1_sum {ι : Type*} (s : Finset ι) (A : ι → SOp L) : l1 (∑ i ∈ s, A i) = ∑ i ∈ s, l1 (A i) := by
  ext i j; unfold l1; simp only [Matrix.sum_apply, kroneckerMap_apply]; rw [Finset.sum_mul]
lemma l2_sum {ι : Type*} (s : Finset ι) (A : ι → SOp L) : l2 (∑ i ∈ s, A i) = ∑ i ∈ s, l2 (A i) := by
  ext i j; unfold l2; simp only [Matrix.sum_apply, kroneckerMap_apply]; rw [Finset.mul_sum]
lemma two_Hm (μ : ℝ) : two (Hm L μ) = -((1/2:ℂ) • ∑ e : Link L, Ko e) - (μ:ℂ) • ∑ x, n2 x := by
  have h1 : two (Hm L μ) = two (HX L) - (μ:ℂ) • two (nS L) := by
    unfold Hm two; rw [sub_eq_add_neg, ← neg_smul, l1_add, l2_add, l1_smul, l2_smul]; module
  have h2 : two (nS L) = ∑ x, n2 x := by unfold two; rw [nS_nx, l1_sum, l2_sum, ← Finset.sum_add_distrib]; rfl
  have h3 : two (HX L) = -((1/2:ℂ) • ∑ e : Link L, Ko e) := by
    unfold two HX Exch; rw [← neg_smul, l1_smul, l2_smul, l1_sum, l2_sum, ← smul_add, ← Finset.sum_add_distrib, neg_smul]; congr 3; funext e
    unfold Ko; rw [l1_add, l2_add, l1_mul, l1_mul, l2_mul, l2_mul, l1_star, l1_star, l2_star, l2_star, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]; abel
  rw [h1, h2, h3]
lemma n2_h (x : HI.Site L) : Herm (n2 x) := by rw [n2_d]; exact herm_diag _
lemma We_h (e : Link L) : Herm (We f d e) := (Herm.sum _ fun x => (n2_h x).rsmul _).sub (Herm.rsmul (by unfold Herm; exact conjTranspose_one) _)
lemma Ko_h (e : Link L) : Herm (Ko e) := by unfold Ko Herm; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
lemma Je_h (e : Link L) : Herm (Je (bS L) e) := by
  unfold Je Herm; simp only []; rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
lemma half_r : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; rfl
lemma Fe_h : Herm (Fe f d) := by
  unfold Fe; rw [half_r]; refine Herm.rsmul (Herm.sum _ fun e => ?_) _
  unfold Herm; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, show (We f d e)ᴴ = _ from We_h f d e, show (Je (bS L) e)ᴴ = _ from Je_h e, add_comm]
lemma Oe_h (e : Link L) : Herm (Oe f d e) := by
  unfold Oe; rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl]; refine Herm.add ?_ (Herm.rsmul ?_ _)
  · unfold Herm; rw [conjTranspose_mul, conjTranspose_mul, show (We f d e)ᴴ = _ from We_h f d e, show (Ko e)ᴴ = _ from Ko_h e, mul_assoc]
  · unfold Herm; rw [brk_star, brk_star, show (We f d e)ᴴ = _ from We_h f d e, show (Ko e)ᴴ = _ from Ko_h e]; unfold brk; noncomm_ring
/-- **(A15) domination** -/
theorem fold_dom {β μ : ℝ} (hβ : 0 ≤ β) (h : ℝ) : pf β (two (Hm L μ) - (h:ℂ) • Fe f d) ≤ pf β (two (Hm L μ) - ((h^2:ℝ):ℂ) • ∑ e, Oe f d e) := by
  have hY : Herm (two (Hm L μ)) := two_he (Hm_h μ)
  have h1 := hY.sub ((Fe_h f d).rsmul h)
  have h2 := hY.sub ((Herm.sum Finset.univ fun e => Oe_h f d e).rsmul (h^2))
  rw [← pf_tw4 h1, ← pf_tw4 h2]
  let nd : T4 L → ℝ := fun s => μ * ∑ x, nv x s
  let c : ℝ := ∑ s, |nd s|
  have cn : ∀ s, 0 ≤ nd s + c := fun s => by
    have := Finset.single_le_sum (f := fun s => |nd s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s)
    have := neg_abs_le (nd s); simp only [c]; linarith
  let dg : T4 L → T4 L → ℝ := fun s t => if s = t then nd s + c else 0
  have dg0 : ∀ s t, 0 ≤ dg s t := fun s t => by simp only [dg]; split_ifs; exacts [cn s, le_rfl]
  have Yt : ∀ s t, ((c:ℂ) • (1 : Matrix (T4 L) (T4 L) ℂ) - tw (two (Hm L μ))) s t = ((∑ e, 1/2 * ke e s t + dg s t : ℝ):ℂ) := fun s t => by
    rw [two_Hm, tw_sub, tw_smul, tw_sum, ← neg_smul, tw_smul, tw_sum]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, tw_Ko', tw_n, cx_ap, smul_eq_mul, dg]
    rw [← Finset.mul_sum]; push_cast
    by_cases e : s = t
    · subst e; simp only [diagonal_apply_eq, one_apply_eq, if_true, nd]; push_cast; ring
    · simp only [diagonal_apply_ne _ e, one_apply_ne e, if_neg e]; simp
  let b : Matrix (T4 L) (T4 L) ℝ := fun s t => ∑ e, 1/2 * ke e s t + dg s t + h^2 * ∑ e, ke e s t * ((we f d e s + we f d e t)/2)^2
  refine dom_pf (tw_h h1) (tw_h h2) hβ c b (fun s t => ?_) (fun s t => ?_)
  · rw [tw_sub, tw_smul, sub_sub_eq_add_sub, add_sub_right_comm, Matrix.add_apply, Yt, Matrix.smul_apply, tw_Fe, smul_eq_mul]
    have e1 : ((∑ e, 1/2 * ke e s t + dg s t : ℝ):ℂ) + (h:ℂ) * ∑ e, (((we f d e s + we f d e t)/2 : ℝ):ℂ) * (Complex.I * ((Xe e s t - Ze e s t - (Xe e t s - Ze e t s) : ℝ):ℂ)) =
        ∑ e, (((1/2 * ke e s t : ℝ):ℂ) + ((h * ((we f d e s + we f d e t)/2) * (Xe e s t - Ze e s t - (Xe e t s - Ze e t s)) : ℝ):ℂ) * Complex.I) + (dg s t : ℂ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum, add_right_comm]; congr 2
      exact Finset.sum_congr rfl fun e _ => by push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (dg0 s t)]
    have e2 : b s t = ∑ e, (1/2 * ke e s t + h^2 * (ke e s t * ((we f d e s + we f d e t)/2)^2)) + dg s t := by
      simp only [b]; rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := h^2)]; ring
    rw [e2]; refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)) le_rfl
    set w := (we f d e s + we f d e t)/2
    have k0 := ke0 e s t
    have x1 : |Xe e s t - Ze e s t - (Xe e t s - Ze e t s)| ≤ ke e s t := by
      unfold ke; have := Xe0 e s t; have := Ze0 e s t; have := Xe0 e t s; have := Ze0 e t s
      rw [abs_le]; constructor <;> linarith
    have r0 : 0 ≤ 1/2 * ke e s t + h^2 * (ke e s t * w^2) := by positivity
    refine le_of_sq_le_sq ?_ r0
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have x2 := pow_le_pow_left₀ (abs_nonneg _) x1 2
    rw [sq_abs] at x2
    calc (1/2 * ke e s t)^2 + (h * w * (Xe e s t - Ze e s t - (Xe e t s - Ze e t s)))^2 = (1/2 * ke e s t)^2 + h^2 * w^2 * (Xe e s t - Ze e s t - (Xe e t s - Ze e t s))^2 := by ring
      _ ≤ (1/2 * ke e s t)^2 + h^2 * w^2 * (ke e s t)^2 := by have := mul_le_mul_of_nonneg_left x2 (show 0 ≤ h^2 * w^2 by positivity); linarith
      _ ≤ (1/2 * ke e s t)^2 + h^2 * w^2 * (ke e s t)^2 + (h^2 * (ke e s t * w^2))^2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by ring
  · rw [tw_sub, tw_smul, sub_sub_eq_add_sub, add_sub_right_comm, Matrix.add_apply, Yt, Matrix.smul_apply, tw_sum, Matrix.sum_apply, smul_eq_mul]
    simp only [tw_Oe]; rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
end fold
end FH.HX.Pm
#print axioms FH.HX.Pm.fold_dom
#print axioms FH.HX.Pm.tw_n
#print axioms FH.HX.Pm.tw_Je
#print axioms FH.HX.Pm.tw_Ko
