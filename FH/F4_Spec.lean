/-
FH.F4_Spec: **the form bound of the generator on a rectangle** (proof of Lemma F.4, (F8)): with the field on, without wall, the generator of the letters of a rectangle `L₁ × L₂` is at most
`-2τ min H_B + C|b|²N + C(ε₀ + g)N + C(L₁+L₂+1)` (from Theorem G.4 in the form `SB_all`, all aspect ratios). No axioms, no `sorry`.
-/
import FH.F4_L2
import FH.F4_Fold
open Matrix
open scoped Kronecker
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.F4
open FH FH.HX FH.HX.Pm FH.BR FH.HR
/-! ## Two layers on an open rectangle -/
/-- the open rectangle -/
def oS (a b : ℕ) : FHG.Shape := ⟨a, b, false⟩
/-- the bound of G.4 -/
def Kb (c C : ℝ) (a b : ℕ) (v ν : ℝ) : ℝ := -(2 * FHG.minE (Hr (oS a b))) + v ^ 2 * (a * b) / (2 * c) + v * ν * (a * b) + |v| * |ν - 1| * (a * b) + 2 * (C + 3 * (a + b))
theorem H2_shape : ∃ c > 0, ∃ C > 0, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∀ v ν : ℝ, H2f (oS a b).nb v (Kb c C a b v ν) := by
  obtain ⟨c, c0, -, C, hC, -, -, HA⟩ := SB_all
  refine ⟨c, c0, C, hC, fun a b ha hb v ν φ => ?_⟩
  have M := Mr_nn (HA (oS a b) ha hb)
  have eN : (oS a b).N = a * b := rfl
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have N0 : 0 < (oS a b).N := by rw [eN]; positivity
  have hc : 0 ≤ c / (oS a b).N := by positivity
  have WT : (FHG.Q2X (oS a b))ᵀ = FHG.Q2X (oS a b) := by
    show (Qr (oS a b) ⊗ₖ (1 : Matrix (Cf _) (Cf _) ℝ) + (1 : Matrix (Cf _) (Cf _) ℝ) ⊗ₖ Qr (oS a b))ᵀ = _
    rw [transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, Qr_T, transpose_one]; rfl
  have HT : (FHG.H2X (oS a b))ᵀ = FHG.H2X (oS a b) := by
    show (Hr (oS a b) ⊗ₖ (1 : Matrix (Cf _) (Cf _) ℝ) + (1 : Matrix (Cf _) (Cf _) ℝ) ⊗ₖ Hr (oS a b))ᵀ = _
    rw [transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, Hr_T, transpose_one]; rfl
  let A : Matrix (FHG.I2 (oS a b)) (FHG.I2 (oS a b)) ℝ := v • FHG.Q2X (oS a b) - FHG.H2X (oS a b)
  have AT : Aᵀ = A := by show (v • _ - _)ᵀ = _; rw [transpose_sub, transpose_smul, WT, HT]
  have unit : ∀ ψ : FHG.I2 (oS a b) → ℝ, ψ ⬝ᵥ ψ = 1 → FHG.qf A ψ ≤ Kb c C a b v ν := fun ψ h1 => by
    have t := two_nn hc M ψ h1
    have cs := qf_cs (A := FHG.Q2X (oS a b) - (oS a b).N • 1) (by rw [transpose_sub, WT, transpose_smul, transpose_one]) h1
    have e : FHG.qf (FHG.Q2X (oS a b) - (oS a b).N • 1) ψ = FHG.qf (FHG.Q2X (oS a b)) ψ - (oS a b).N := by rw [qf_sub, Pm.qf_smul, qf_one, h1, mul_one]
    rw [e] at cs
    have := g6 (v := v) (ν := ν) c0 N0 t cs
    show FHG.qf (v • _ - _) ψ ≤ _
    rw [qf_sub, Pm.qf_smul]; unfold Kb; rw [← eN]
    have e2 : ((oS a b).a : ℝ) = a := rfl
    have e3 : ((oS a b).b : ℝ) = b := rfl
    rw [e2, e3] at this
    linarith
  have hom : ∀ ψ : FHG.I2 (oS a b) → ℝ, FHG.qf A ψ ≤ Kb c C a b v ν * (ψ ⬝ᵥ ψ) := fun ψ => by
    have p0 : 0 ≤ ψ ⬝ᵥ ψ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases p0.eq_or_lt with h | h
    · have z : ψ = 0 := funext fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ψ i)).1 h.symm i (Finset.mem_univ i))
      subst z; unfold FHG.qf; simp
    · set r := ψ ⬝ᵥ ψ
      have hr : 0 < Real.sqrt r := Real.sqrt_pos.2 h
      have rr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt h.le
      have u := unit ((Real.sqrt r)⁻¹ • ψ) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, rr]; exact inv_mul_cancel₀ h.ne')
      have q : FHG.qf A ((Real.sqrt r)⁻¹ • ψ) = r⁻¹ * FHG.qf A ψ := by
        unfold FHG.qf; rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, rr]
      rw [q, inv_mul_le_iff₀ h] at u; linarith
  have cA : ((v:ℂ) • (y1 (nG (oS a b).V) + y2 (nG (oS a b).V)) - (y1 (HN (oS a b).nb) + y2 (HN (oS a b).nb))) = cx A := by
    have k1 : ∀ X : Matrix (Cf (oS a b)) (Cf (oS a b)) ℝ, cx (X ⊗ₖ (1 : Matrix (Cf _) (Cf _) ℝ) + (1 : Matrix (Cf _) (Cf _) ℝ) ⊗ₖ X) = y1 (cx X) + y2 (cx X) := fun X => by
      rw [cx_add]; congr 1
      · ext ⟨i, i'⟩ ⟨j, j'⟩; unfold y1; rw [cx_ap, kroneckerMap_apply, kroneckerMap_apply, cx_ap, ← cx_one, cx_ap]; push_cast; rfl
      · ext ⟨i, i'⟩ ⟨j, j'⟩; unfold y2; rw [cx_ap, kroneckerMap_apply, kroneckerMap_apply, cx_ap, ← cx_one, cx_ap]; push_cast; rfl
    show _ = cx (v • FHG.Q2X (oS a b) - FHG.H2X (oS a b))
    rw [cx_sub, cx_smul]
    have q1 : cx (FHG.Q2X (oS a b)) = y1 (nG (oS a b).V) + y2 (nG (oS a b).V) := by rw [← cx_Qr]; exact k1 (Qr (oS a b))
    have q2 : cx (FHG.H2X (oS a b)) = y1 (HN (oS a b).nb) + y2 (HN (oS a b).nb) := by rw [← cx_Hr]; exact k1 (Hr (oS a b))
    rw [q1, q2]
  rw [cA, ev_cx AT]
  have n : ‖φ‖ ^ 2 = reV φ ⬝ᵥ reV φ + imV φ ⬝ᵥ imV φ := by
    rw [EuclideanSpace.norm_sq_eq]; unfold dotProduct; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; rfl
  rw [n, mul_add]; exact add_le_add (hom _) (hom _)
/-- another set of sites -/
theorem H2_pb {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] (e : S ≃ S') {nb : S' → Bool → Option S'} {v Kk : ℝ} (h : H2f nb v Kk) : H2f (pb e nb) v Kk := fun φ => by
  let σ : B2 S ≃ B2 S' := Equiv.prodCongr (ar e) (ar e)
  have k1 : ∀ X : Matrix (S' → Bool) (S' → Bool) ℂ, y1 (X.submatrix (ar e) (ar e)) = (y1 X).submatrix σ σ := fun X => by
    ext ⟨i, i'⟩ ⟨j, j'⟩; unfold y1; rw [submatrix_apply, kroneckerMap_apply, submatrix_apply]
    show _ = X (ar e i) (ar e j) * (1 : Matrix (S' → Bool) (S' → Bool) ℂ) (ar e i') (ar e j')
    simp only [one_apply, (ar e).injective.eq_iff]
  have k2 : ∀ X : Matrix (S' → Bool) (S' → Bool) ℂ, y2 (X.submatrix (ar e) (ar e)) = (y2 X).submatrix σ σ := fun X => by
    ext ⟨i, i'⟩ ⟨j, j'⟩; unfold y2; rw [submatrix_apply, kroneckerMap_apply, submatrix_apply]
    show _ = (1 : Matrix (S' → Bool) (S' → Bool) ℂ) (ar e i) (ar e j) * X (ar e i') (ar e j')
    simp only [one_apply, (ar e).injective.eq_iff]
  have := h (mv σ φ)
  rw [mv_norm] at this
  rw [nG_ar e, HN_pb, k1, k2, k1, k2]
  refine le_trans (le_of_eq ?_) this
  rw [← mv_ev]; rfl
/-! ## Bond sums -/
section bd
variable {S : Type} [Fintype S] [DecidableEq S]
/-- change at two sites -/
def up2 {S : Type} [DecidableEq S] (x y : S) (s : S → Letter) (q : Letter × Letter) : S → Letter := Function.update (Function.update s x q.1) y q.2
theorem agr_sum {x y : S} (h : x ≠ y) (s : S → Letter) (G : (S → Letter) → ℝ) (h0 : ∀ t, ¬ Agr x y s t → G t = 0) : ∑ t, G t = ∑ q : Letter × Letter, G (up2 x y s q) := by
  have ux : ∀ q, up2 x y s q x = q.1 := fun q => by unfold up2; rw [Function.update_of_ne h, Function.update_self]
  have uy : ∀ q, up2 x y s q y = q.2 := fun q => by unfold up2; rw [Function.update_self]
  symm
  refine Finset.sum_of_injOn (up2 x y s) (fun q _ q' _ e => ?_) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun t _ ht => h0 t fun ha => ht ?_) fun _ _ => rfl
  · exact Prod.ext (by rw [← ux q, ← ux q', e]) (by rw [← uy q, ← uy q', e])
  · refine ⟨(t x, t y), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    funext z; unfold up2
    by_cases hy : z = y
    · rw [hy, Function.update_self]
    · rw [Function.update_of_ne hy]; by_cases hx : z = x
      · rw [hx, Function.update_self]
      · rw [Function.update_of_ne hx]; exact ha z hx hy
theorem Mb_nn (x y : S) (s t) : 0 ≤ Mb x y s t := by unfold Mb; split_ifs <;> norm_num
theorem ord_sym : ∀ a b a' b' : Letter, ordMove a b a' b' = ordMove a' b' a b := by decide
theorem ord_dn : ∀ a b a' b' : Letter, ordMove a b a' b' = true → |a.n - a'.n| ≤ 1 := by decide
theorem Mb_sym (x y : S) (s t) : Mb x y s t = Mb x y t s := by
  unfold Mb; congr 1; rw [ord_sym (s x)]; refine propext (and_congr_left' ⟨fun h z a b => (h z a b).symm, fun h z a b => (h z a b).symm⟩)
theorem Mb_deg {x y : S} (h : x ≠ y) (s) : ∑ t, Mb x y s t ≤ 16 := by
  rw [agr_sum h s (fun t => Mb x y s t) fun t ht => if_neg fun k => ht k.1]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans (le_of_eq ?_)
  · unfold Mb; split_ifs <;> norm_num
  · rw [Finset.card_univ, Fintype.card_prod]; norm_num [show Fintype.card Letter = 4 from rfl]
/-- the symmetric part of the field costs `β²` -/
theorem Mb_cosh {x y : S} (h : x ≠ y) {β : ℝ} (hβ : |β| ≤ 1) (F : (S → Letter) → ℝ) :
    ∑ s, ∑ t, Mb x y s t * Real.exp (β * ((s x).n - (t x).n : ℤ)) * F s * F t ≤ ∑ s, ∑ t, Mb x y s t * F s * F t + 16 * β ^ 2 * ∑ s, F s ^ 2 := by
  set A := ∑ s, ∑ t, Mb x y s t * Real.exp (β * ((s x).n - (t x).n : ℤ)) * F s * F t with hA
  have sw : A = ∑ s, ∑ t, Mb x y s t * Real.exp (-(β * ((s x).n - (t x).n : ℤ))) * F s * F t := by
    rw [hA, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Mb_sym x y t s, show β * ((t x).n - (s x).n : ℤ) = -(β * ((s x).n - (t x).n : ℤ)) by push_cast; ring]; ring
  have tm : ∀ s t, Mb x y s t * Real.exp (β * ((s x).n - (t x).n : ℤ)) * F s * F t + Mb x y s t * Real.exp (-(β * ((s x).n - (t x).n : ℤ))) * F s * F t ≤
      2 * (Mb x y s t * F s * F t) + β ^ 2 * (Mb x y s t * F s ^ 2 + Mb x y t s * F t ^ 2) := fun s t => by
    rw [Mb_sym x y t s]
    by_cases hm : Agr x y s t ∧ ordMove (s x) (s y) (t x) (t y) = true
    · have e : Mb x y s t = 1 := if_pos hm
      rw [e]
      set m := β * ((s x).n - (t x).n : ℤ) with hm'
      have d := ord_dn _ _ _ _ hm.2
      have d' : |(((s x).n - (t x).n : ℤ) : ℝ)| ≤ 1 := by rw [← Int.cast_abs]; exact_mod_cast d
      have m1 : |m| ≤ |β| := by rw [hm', abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) d'
      have m2 : m ^ 2 ≤ β ^ 2 := sq_le_sq.2 m1
      have a1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (m1.trans hβ))).2
      have a2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -m) (by rw [abs_neg]; exact m1.trans hβ))).2
      have l0 : 2 ≤ Real.exp m + Real.exp (-m) := by have := Real.add_one_le_exp m; have := Real.add_one_le_exp (-m); linarith
      have l1 : Real.exp m + Real.exp (-m) - 2 ≤ 2 * β ^ 2 := by rw [neg_sq] at a2; linarith
      have q : F s * F t ≤ (F s ^ 2 + F t ^ 2) / 2 := by nlinarith [sq_nonneg (F s - F t)]
      have q0 : 0 ≤ (F s ^ 2 + F t ^ 2) / 2 := by positivity
      have := mul_le_mul_of_nonneg_left q (show 0 ≤ Real.exp m + Real.exp (-m) - 2 by linarith)
      have := mul_le_mul_of_nonneg_right l1 q0
      nlinarith
    · have e : Mb x y s t = 0 := if_neg hm
      rw [e]; simp
  have su := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => tm s t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at su
  rw [← hA, ← sw] at su
  have d1 : ∑ s, ∑ t, Mb x y s t * F s ^ 2 ≤ 16 * ∑ s, F s ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (Mb_deg h s) (sq_nonneg _)
  have d2 : ∑ s, ∑ t, Mb x y t s * F t ^ 2 ≤ 16 * ∑ s, F s ^ 2 := by rw [Finset.sum_comm]; exact d1
  have := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (sq_nonneg β)
  linarith
end bd
/-! ## The generator -/
section gen
variable {R : Finset Site}
theorem st2 {x y : {z // z ∈ R}} (hxy : x ≠ y) (a b a' b' : Letter) (σ : XR R) (f : XR R → ℝ) :
    opt f (stR R [⟨x, a, a'⟩, ⟨y, b, b'⟩] σ) = if σ x = a ∧ σ y = b then f (up2 x y σ (a', b')) else 0 := by
  have ex : ∀ z : {z // z ∈ R}, exw R σ z = σ z := fun z => by unfold exw; rw [dif_pos z.2]
  have ne : (y : Site) ≠ x := fun h => hxy (Subtype.ext h.symm)
  unfold stR runUnits Unit1.app
  by_cases h1 : σ x = a
  · by_cases h2 : σ y = b
    · rw [if_pos (by rw [ex]; exact h1), if_pos ⟨h1, h2⟩]
      simp only [Option.bind_some, runUnits, Unit1.app]
      rw [if_pos (by rw [Function.update_of_ne ne, ex]; exact h2)]
      simp only [Option.bind_some, Option.map_some, opt]
      congr 1; funext z; unfold rsw up2
      by_cases hy : z = y
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne fun h => hy (Subtype.ext h)]
        by_cases hx : z = x
        · rw [hx, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx (Subtype.ext h), ex]
    · rw [if_pos (by rw [ex]; exact h1), if_neg fun h => h2 h.2]
      simp only [Option.bind_some, runUnits, Unit1.app]
      rw [if_neg (by rw [Function.update_of_ne ne, ex]; exact h2)]; rfl
  · rw [if_neg (by rw [ex]; exact h1), if_neg fun h => h1 h.1]; rfl
/-- one action between two vectors -/
theorem act_cs {m : XR R → Option (XR R)} (hm : Pinj m) (f : Eu (XR R)) : ∑ σ, f σ * opt f (m σ) ≤ ‖f‖ ^ 2 := by
  have h1 : ∑ σ, f σ * opt f (m σ) = Inner.inner ℝ (ua m f) f := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun σ _ => by rw [ua_ap]; simp [mul_comm]
  rw [h1]
  refine (real_inner_le_norm _ _).trans ?_
  rw [pow_two]; exact mul_le_mul_of_nonneg_right (ua_norm hm f) (norm_nonneg _)
theorem nbr_ne (x : Site) (h : Bool) : x ≠ nbr x h := by
  cases h <;> intro e
  · have := congrArg Prod.snd e; simp [nbr] at this
  · have := congrArg Prod.fst e; simp [nbr] at this
open Classical in
/-- the free events of `R` as a sum over sites, bonds and labels -/
theorem evs_sum (R : Finset Site) (G : FreeEvent → ℝ) : ∑ e ∈ evs R, G e = (∑ x ∈ R, ∑ h : Bool, ∑ q : Letter × Letter, ∑ q' : Letter × Letter, G (.move x h q.1 q.2 q'.1 q'.2)) + ∑ x ∈ R, ∑ q : Letter × Letter, G (.pin x q.1 q.2) := by
  unfold evs
  rw [Finset.sum_union]
  · congr 1
    · rw [Finset.sum_image (fun p _ q _ e => by
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p; obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
        simp only [FreeEvent.move.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl), Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fintype.sum_prod_type]
    · rw [Finset.sum_image (fun p _ q _ e => by
        obtain ⟨p1, p2, p3⟩ := p; obtain ⟨q1, q2, q3⟩ := q
        simp only [FreeEvent.pin.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; rfl), Finset.sum_product]
  · rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨q, -, h⟩ := Finset.mem_image.1 h2; exact absurd h (by simp)
/-- **the form bound of the generator** for a graph `nb` that is the nearest-neighbour graph of `R` -/
theorem gen_form {P : Params} {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {nb : {z // z ∈ R} → Bool → Option {z // z ∈ R}} (hnb : ∀ x h y, nb x h = some y ↔ (y : Site) = nbr x h) {Kk : ℝ} (H : H2f nb (b 2 / P.τ) Kk) :
    Fm P g b R (P.τ * Kk + 2 * P.τ * |P.μ| * R.card + 16 * Real.sqrt 2 * g * P.τ * R.card + 16 * P.τ * n3 b ^ 2 * R.card) := by
  classical
  intro f
  have τ0 := P.hτ
  have F2 : ‖f‖ ^ 2 = ∑ σ, f σ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun σ _ => by rw [Real.norm_eq_abs, sq_abs]
  have n0 := sq_nonneg ‖f‖
  have e0 : Inner.inner ℝ f (MR R (vE P b R) (kE P g b R) f) = ∑ σ, vE P b R (exw R σ) * f σ ^ 2 + ∑ e ∈ evs R, kE P g b R e * ∑ σ, f σ * opt f (stR R e.units σ) := by
    rw [PiLp.inner_apply]
    have : ∀ σ : XR R, Inner.inner ℝ (f σ) (MR R (vE P b R) (kE P g b R) f σ) = vE P b R (exw R σ) * f σ ^ 2 + ∑ e ∈ evs R, kE P g b R e * (f σ * opt f (stR R e.units σ)) := fun σ => by
      show Inner.inner ℝ (f σ) (gn _ _ _ _ f σ) = _
      rw [gn_ap, real_inner_eq_re_inner, RCLike.inner_apply]
      simp only [conj_trivial, RCLike.re_to_real, add_mul, Finset.sum_mul]
      congr 1; · ring
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_add_distrib, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
  have cR : ∀ σ : XR R, (count R (exw R σ) : ℝ) = cW σ := fun σ => by
    unfold count cW; push_cast
    rw [← Finset.sum_coe_sort R]; exact Finset.sum_congr rfl fun x _ => by unfold exw; rw [dif_pos x.2]
  have cb : ∀ σ : XR R, 0 ≤ cW σ ∧ cW σ ≤ 2 * R.card := fun σ => by
    have := count_bounds R (exw R σ); rw [← cR]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  -- diagonal
  have d : ∑ σ, vE P b R (exw R σ) * f σ ^ 2 ≤ 2 * P.τ * |P.μ| * R.card * ‖f‖ ^ 2 + P.τ * (b 2 / P.τ * ∑ σ, cW σ * f σ ^ 2) := by
    rw [F2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    unfold vE; rw [cR]
    have e : P.τ * (b 2 / P.τ * (cW σ * f σ ^ 2)) = b 2 * (cW σ * f σ ^ 2) := by field_simp
    rw [e]
    have h1 : P.μ * cW σ ≤ |P.μ| * (2 * R.card) := (mul_le_mul_of_nonneg_right (le_abs_self _) (cb σ).1).trans (mul_le_mul_of_nonneg_left (cb σ).2 (abs_nonneg _))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 τ0.le) (sq_nonneg (f σ))
    linarith
  -- pins
  have p : ∑ x ∈ R, ∑ q : Letter × Letter, kE P g b R (.pin x q.1 q.2) * ∑ σ, f σ * opt f (stR R (FreeEvent.pin x q.1 q.2).units σ) ≤ 16 * Real.sqrt 2 * g * P.τ * R.card * ‖f‖ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (16 * (Real.sqrt 2 * g * P.τ * ‖f‖ ^ 2)) fun x hx => (Finset.sum_le_card_nsmul _ _ (Real.sqrt 2 * g * P.τ * ‖f‖ ^ 2) fun q _ => ?_).trans (le_of_eq ?_)).trans (le_of_eq ?_)
    · have a := act_cs (stR_inj (R := R) (us := (FreeEvent.pin x q.1 q.2).units) (fun u hu => by simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu; rw [hu]; exact hx)) f
      refine (mul_le_mul_of_nonneg_left a (kE_nn hg _ _ _)).trans (mul_le_mul_of_nonneg_right ?_ n0)
      unfold kE; split_ifs
      · simp only [amplitude, mvE, Real.exp_zero, mul_one]; exact le_rfl
      · positivity
    · rw [Finset.card_univ, Fintype.card_prod]; norm_num [show Fintype.card Letter = 4 from rfl]
    · rw [nsmul_eq_mul]; ring
  -- moves
  have m1 : ∀ x : {z // z ∈ R}, ∀ h : Bool, ∑ q : Letter × Letter, ∑ q' : Letter × Letter, kE P g b R (.move x h q.1 q.2 q'.1 q'.2) * ∑ σ, f σ * opt f (stR R (FreeEvent.move x h q.1 q.2 q'.1 q'.2).units σ) ≤
      P.τ / 2 * (bt nb (x, h) f + 16 * n3 b ^ 2 * ‖f‖ ^ 2) := fun x h => by
    unfold bt; dsimp only
    cases hy : nb x h with
    | none =>
      dsimp only
      have no : nbr x h ∉ R := fun hm => by
        have := (hnb x h ⟨_, hm⟩).2 rfl; rw [hy] at this; exact absurd this (by simp)
      rw [Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => by
        rw [show kE P g b R (.move x h q.1 q.2 q'.1 q'.2) = 0 from if_neg fun k => no k.2.1, zero_mul]]
      positivity
    | some y =>
      dsimp only
      have hy' : (y : Site) = nbr x h := (hnb x h y).1 hy
      have ne : x ≠ y := fun e => nbr_ne x h (by rw [← hy', ← e])
      set β : ℝ := if h then b 0 else b 1 with hβ
      have β1 : |β| ≤ n3 b := by rw [hβ]; split_ifs <;> exact abs_le_n3 b _
      have key : ∑ q : Letter × Letter, ∑ q' : Letter × Letter, kE P g b R (.move x h q.1 q.2 q'.1 q'.2) * ∑ σ, f σ * opt f (stR R (FreeEvent.move x h q.1 q.2 q'.1 q'.2).units σ) =
          P.τ / 2 * ∑ s, ∑ t, Mb x y s t * Real.exp (β * ((s x).n - (t x).n : ℤ)) * f s * f t := by
        have r : ∀ s : XR R, ∑ t, Mb x y s t * Real.exp (β * ((s x).n - (t x).n : ℤ)) * f s * f t =
            ∑ q' : Letter × Letter, (if ordMove (s x) (s y) q'.1 q'.2 = true then Real.exp (β * ((s x).n - q'.1.n : ℤ)) else 0) * f s * f (up2 x y s q') := fun s => by
          rw [agr_sum ne s _ fun t ht => by rw [show Mb x y s t = 0 from if_neg fun k => ht k.1]; ring]
          refine Finset.sum_congr rfl fun q _ => ?_
          have ux : up2 x y s q x = q.1 := by unfold up2; rw [Function.update_of_ne ne, Function.update_self]
          have uy : up2 x y s q y = q.2 := by unfold up2; rw [Function.update_self]
          have ag : Agr x y s (up2 x y s q) := fun z hx hy => by unfold up2; rw [Function.update_of_ne hy, Function.update_of_ne hx]
          unfold Mb; rw [ux, uy]
          by_cases o : ordMove (s x) (s y) q.1 q.2 = true
          · rw [if_pos ⟨ag, o⟩, if_pos o, one_mul]
          · rw [if_neg fun k => o k.2, if_neg o, zero_mul]
        have kv : ∀ q q' : Letter × Letter, kE P g b R (.move x h q.1 q.2 q'.1 q'.2) = P.τ / 2 * if ordMove q.1 q.2 q'.1 q'.2 = true then Real.exp (β * (q.1.n - q'.1.n : ℤ)) else 0 := fun q q' => by
          unfold kE
          by_cases o : ordMove q.1 q.2 q'.1 q'.2 = true
          · rw [if_pos o, if_pos ⟨x.2, by rw [← hy']; exact y.2, o⟩]; rfl
          · rw [if_neg o, if_neg fun k => o k.2.2, mul_zero]
        have un : ∀ q q' : Letter × Letter, (FreeEvent.move x h q.1 q.2 q'.1 q'.2).units = [⟨x, q.1, q'.1⟩, ⟨y, q.2, q'.2⟩] := fun q q' => by unfold FreeEvent.units; rw [hy']
        simp only [un, st2 ne, kv, r]
        rw [Finset.mul_sum]
        calc _ = ∑ q : Letter × Letter, ∑ q' : Letter × Letter, ∑ s : XR R, P.τ / 2 * (if ordMove q.1 q.2 q'.1 q'.2 = true then Real.exp (β * (q.1.n - q'.1.n : ℤ)) else 0) * (f s * if s x = q.1 ∧ s y = q.2 then f (up2 x y s (q'.1, q'.2)) else 0) := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_; rw [Finset.mul_sum]
          _ = ∑ s : XR R, ∑ q' : Letter × Letter, ∑ q : Letter × Letter, P.τ / 2 * (if ordMove q.1 q.2 q'.1 q'.2 = true then Real.exp (β * (q.1.n - q'.1.n : ℤ)) else 0) * (f s * if s x = q.1 ∧ s y = q.2 then f (up2 x y s (q'.1, q'.2)) else 0) := by
              rw [Finset.sum_comm]; rw [Finset.sum_congr rfl fun q' _ => Finset.sum_comm]; rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
              rw [Finset.sum_eq_single (s x, s y)]
              · rw [if_pos (show s x = (s x, s y).1 ∧ s y = (s x, s y).2 from ⟨rfl, rfl⟩)]; ring
              · intro q _ hq; rw [if_neg (show ¬ (s x = q.1 ∧ s y = q.2) from fun k => hq (Prod.ext k.1.symm k.2.symm))]; ring
              · intro k; exact absurd (Finset.mem_univ _) k
      rw [key]
      refine mul_le_mul_of_nonneg_left ((Mb_cosh ne (β1.trans hb) f).trans ?_) (by positivity)
      rw [← F2]
      have : β ^ 2 ≤ n3 b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) β1 2
      have := mul_le_mul_of_nonneg_right this n0
      linarith
  have m : ∑ x ∈ R, ∑ h : Bool, ∑ q : Letter × Letter, ∑ q' : Letter × Letter, kE P g b R (.move x h q.1 q.2 q'.1 q'.2) * ∑ σ, f σ * opt f (stR R (FreeEvent.move x h q.1 q.2 q'.1 q'.2).units σ) ≤
      P.τ * (1/2 * ∑ p, bt nb p f) + 16 * P.τ * n3 b ^ 2 * R.card * ‖f‖ ^ 2 := by
    rw [← Finset.sum_coe_sort R]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => m1 x h).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul]
    push_cast; ring
  have ff := fold_form (nb := nb) (fun x j y h => fun e => nbr_ne x j (by rw [← (hnb x j y).1 h, ← e])) H (f : XR R → ℝ)
  rw [← F2] at ff
  have ff' := mul_le_mul_of_nonneg_left ff τ0.le
  rw [e0, evs_sum]
  linarith
end gen
end FH.F4
#print axioms FH.F4.H2_shape
#print axioms FH.F4.gen_form
