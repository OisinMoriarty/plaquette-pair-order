/-
FH.PB_A16b: **Lemma A.4(1) and (A11) on the torus `tor d` with tilts**: hop decompositions of `S₁, S₂, A₂` with tilts (`gS1_h`, `gS2_h`, `gA2_h`), `P A₂(e,e') P = 0` for two bonds (`PAP_ne`), `P A₂(e,e) P = φ_e - Q φ_e Q + J_* (e^θ b†_n b_f + e^{-θ} b†_f b_n)` (`PAP_eq`). No axioms, no `sorry`.
-/
import FH.PB_A16a
open FH.HI.Local (o2)
open Matrix FH.HX.Pm FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PB
section gen
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
include hD
lemma P2g {a b : S} (h : a ≠ b) : (D.PX {a,b} : MM) = D.pS a * D.pS b := by
  rw [PX_ins hD (by simpa using h), ← insert_empty_eq b, PX_ins hD (by simp), PX_emp, mul_one]
/-- `P W R W P` for any order with two consecutive first places -/
theorem edge_gen (ho : Function.Injective o) {u w : S} (huw : u ≠ w) (o0 : o u = 0) (o1 : o w = 1) {x y : S} (hxy : x ≠ y) :
    (D.PX {x,y} : MM) * (Wop o D.r x y * D.RX o {x,y} * Wop o D.r x y) * D.PX {x,y} =
      -((D.v0:ℂ) • D.PX {x,y} + (D.f:ℂ) • (((D.bF x)ᴴ * D.bF x + (D.bF y)ᴴ * D.bF y) * D.PX {x,y}) + (D.Js:ℂ) • ((D.bF x)ᴴ * D.bF y + (D.bF y)ᴴ * D.bF x)) := by
  have P2 : ∀ (S : Type) [Fintype S] [DecidableEq S] (a b : S), a ≠ b → (D.PX {a,b} : Matrix (S → Loc) (S → Loc) ℂ) = D.pS a * D.pS b := fun S _ _ a b h => P2g hD h
  have hb : ∀ b, hTwo huw (D.bF b) = D.bF (pl2 u w b) := fun b => hm_emb huw b _
  have hp : ∀ b, hTwo huw (D.pS b) = D.pS (pl2 u w b) := fun b => hm_emb huw b _
  have hR : hTwo huw (D.RX o2 {false,true}) = D.RX o {u,w} := by
    obtain ⟨a1, a2, a3, a4⟩ := RX_alg hD (o := o2) {false,true}
    obtain ⟨b1, b2, b3, b4⟩ := RX_alg hD (o := o) {u,w}
    have k : hTwo huw (kX D o2 {false,true}) = kX D o {u,w} := by
      unfold kX; rw [Finset.sum_pair (by simp), Finset.sum_pair huw, hm_add, hm_hx huw ho o0 o1, hm_hx huw ho o0 o1]; rfl
    have p : hTwo huw (D.PX {false,true}) = D.PX {u,w} := by rw [P2 _ _ _ (by simp), P2 _ _ _ huw, hm_mul, hp, hp]; rfl
    have a2' := congrArg (hTwo huw) a2; have a3' := congrArg (hTwo huw) a3
    rw [hm_mul, k] at a2'
    rw [hm_mul, p, show hTwo huw 0 = 0 by have := hm_smul huw 0 0; simpa using this] at a3'
    have q : hTwo huw (D.QX {false,true}) = 1 - D.PX {u,w} := by unfold Local.QX; rw [hm_sub, hm_one, p]
    rw [q] at a2'
    exact inv_uniq a2' b1 a3' b4
  have key := congrArg (hTwo huw) (two_plaq hD)
  simp only [hm_mul, hm_neg, hm_add, hm_smul, hm_star, hR, hm_W huw ho o0 o1, hb, hp] at key
  obtain ⟨g, g1, g2⟩ : ∃ g : S ≃ S, g u = x ∧ g w = y := by
    refine ⟨(Equiv.swap u x).trans (Equiv.swap (Equiv.swap u x w) y), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hxy]
      intro h; have := congrArg (Equiv.swap u x) h; rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this; exact huw this
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨U, hU, -⟩ := exists_im o ho g
  have k2 := congrArg (cj U) key
  have im : ({u,w} : Finset S).image g = {x,y} := by rw [Finset.image_insert, Finset.image_singleton, g1, g2]
  have pu : pl2 u w false = u := rfl
  have pw : pl2 u w true = w := rfl
  simp only [cj_mul hU.u2, cj_neg, cj_add, cj_smul, cj_star, cov_RX hU, cov_Wop hU, cov_b hD hU, cov_p hD hU, im, pu, pw, g1, g2] at k2
  rw [P2 _ _ _ hxy]; exact k2
omit hD in
lemma Wh_gr' {x y z : S} (r : ℝ) (σ d : Bool) : FH.AR.Gr (Zz z) (sz x z * sz y z) (-∑ i : ZMod 4, ∑ j : ZMod 4, (Tm r i j : ℂ) • (let h := (cOp o x (i, σ))ᴴ * cOp o y (j, σ); if d then h else hᴴ)) := by
  refine FH.AR.Gr.neg (FH.AR.Gr.sum _ fun i _ => FH.AR.Gr.sum _ fun j _ => FH.AR.Gr.smul _ ?_)
  dsimp only; split_ifs
  · exact hop_gr _ _ _ _ _
  · exact gr_star (Zz_star z) (ss _ _ _) (ssr _ _ _) (hop_gr _ _ _ _ _)
/-! conjugation by the count of one place -/
def Tn (y : S) (θ : ℝ) : MM := diagonal fun s => (Real.exp (θ * nup (s y)) : ℂ)
omit hD in
lemma Tn_mul (y : S) (θ : ℝ) : (Tn y θ : MM) * Tn y (-θ) = 1 := by
  unfold Tn; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s
  rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
omit hD in
lemma Tn_emb (y : S) (θ : ℝ) : (Tn y θ : MM) = emb y (diagonal fun a : Loc => (Real.exp (θ * nup a) : ℂ)) := by
  ext s t; rw [emb_entry]; unfold Tn
  by_cases h : s = t
  · subst h; rw [diagonal_apply_eq, if_pos fun _ _ => rfl, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    split_ifs with h2
    · rw [diagonal_apply_ne]; intro h3; apply h; funext z; by_cases e : z = y
      · rw [e]; exact h3
      · exact h2 z e
    · rfl
omit hD in
lemma dg_cm {O : Matrix Loc Loc ℂ} (h : ∀ a b, O a b ≠ 0 → nup a = nup b) (θ : ℝ) : (diagonal fun a : Loc => (Real.exp (θ * nup a) : ℂ)) * O = O * diagonal fun a : Loc => (Real.exp (θ * nup a) : ℂ) := by
  ext a b; rw [diagonal_mul, mul_diagonal]
  by_cases e : O a b = 0
  · rw [e]; ring
  · rw [h a b e]; ring
omit hD in
lemma Tn_cm {O : Matrix Loc Loc ℂ} (h : ∀ a b, O a b ≠ 0 → nup a = nup b) (x y : S) (θ : ℝ) : (Tn y θ : MM) * emb x O = emb x O * Tn y θ := by
  rw [Tn_emb]
  by_cases e : y = x
  · subst e; rw [emb_mul, emb_mul, dg_cm h]
  · exact emb_comm e _ _
omit hD in
lemma Tn_hx (x y : S) (θ : ℝ) : (Tn y θ : MM) * D.hx o x = D.hx o x * Tn y θ := by
  rw [hx_emb]; exact Tn_cm (fun a b h => (hr_cons (D := D) (by rw [hl_real] at h; exact_mod_cast h)).1) _ _ _
omit hD in
lemma Tn_RX (X : Finset S) (y : S) (θ : ℝ) : (Tn y θ : MM) * D.RX o X = D.RX o X * Tn y θ := by
  unfold Local.RX
  exact (fcal_comm (kX_herm (D := D) (o := o) X) _ (by unfold kX; rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (Tn_hx x y θ).symm)).symm
lemma Tn_PX (X : Finset S) (y : S) (θ : ℝ) : (Tn y θ : MM) * D.PX X = D.PX X * Tn y θ := by
  induction X using Finset.induction_on with
  | empty => rw [PX_emp]; simp
  | insert x X hx ih => rw [PX_ins hD hx, ← mul_assoc, show (Tn y θ : MM) * D.pS x = D.pS x * Tn y θ from Tn_cm (fun a b h => (p_num hD a b h).1) _ _ _, mul_assoc, ih, mul_assoc]
/-- conjugation -/
def tj (y : S) (θ : ℝ) (A : MM) : MM := Tn y θ * A * Tn y (-θ)
omit hD in
lemma tj_mul (y : S) (θ : ℝ) (A B : MM) : tj y θ (A * B) = tj y θ A * tj y θ B := by
  have h := Tn_mul y (-θ); rw [neg_neg] at h
  unfold tj; calc _ = Tn y θ * A * 1 * B * Tn y (-θ) := by simp only [mul_assoc, one_mul, mul_one]
    _ = _ := by rw [← h]; simp only [mul_assoc]
omit hD in
lemma tj_add (y : S) (θ : ℝ) (A B : MM) : tj y θ (A + B) = tj y θ A + tj y θ B := by unfold tj; noncomm_ring
omit hD in
lemma tj_neg (y : S) (θ : ℝ) (A : MM) : tj y θ (-A) = -tj y θ A := by unfold tj; noncomm_ring
omit hD in
lemma tj_smul (y : S) (θ : ℝ) (c : ℂ) (A : MM) : tj y θ (c • A) = c • tj y θ A := by unfold tj; rw [mul_smul_comm, smul_mul_assoc]
omit hD in
lemma tj_sum {ι : Type*} (y : S) (θ : ℝ) (s : Finset ι) (A : ι → MM) : tj y θ (∑ i ∈ s, A i) = ∑ i ∈ s, tj y θ (A i) := by unfold tj; rw [Finset.mul_sum, Finset.sum_mul]
omit hD in
lemma tj_fix {y : S} {θ : ℝ} {A : MM} (h : Tn y θ * A = A * Tn y θ) : tj y θ A = A := by unfold tj; rw [h, mul_assoc, Tn_mul, mul_one]
omit hD in
/-- a matrix that changes the count at `y` by `n` -/
lemma tj_sh {y : S} {θ : ℝ} {A : MM} {n : ℤ} (h : ∀ s t, A s t ≠ 0 → (nup (s y) : ℤ) = nup (t y) + n) : tj y θ A = (Real.exp (θ * n) : ℂ) • A := by
  ext s t; unfold tj Tn; rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases e : A s t = 0
  · rw [e]; ring
  · have h1 := h s t e
    have h2 : (nup (s y) : ℝ) = nup (t y) + n := by exact_mod_cast h1
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, h2]; congr 3; ring
omit hD in
lemma hop_nup {x y : S} (hxy : x ≠ y) (i j : ZMod 4) (σ : Bool) (s t : S → Loc) (h : ((cOp o x (i,σ))ᴴ * cOp o y (j,σ)) s t ≠ 0) : (nup (s y) : ℤ) = nup (t y) + (if σ then -1 else 0 : ℤ) := by
  rw [mul_apply] at h
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hr; have h2 := right_ne_zero_of_mul hr
  rw [conjTranspose_apply, star_ne_zero, cOp_entry] at h1
  rw [cOp_entry] at h2
  obtain ⟨-, e1⟩ : s x (i,σ) = true ∧ r = rem s x (i,σ) := by by_contra hc; exact h1 (if_neg hc)
  obtain ⟨t1, e2⟩ : t y (j,σ) = true ∧ r = rem t y (j,σ) := by by_contra hc; exact h2 (if_neg hc)
  have q1 : r y = s y := by rw [e1]; exact Function.update_of_ne hxy.symm _ _
  have q2 : r y = Function.update (t y) (j,σ) false := by rw [e2]; exact Function.update_self _ _ _
  have := nup_upd (t y) j σ t1
  rw [← q1, q2]; cases σ <;> simp at this ⊢ <;> omega
end gen
end FH.PB
