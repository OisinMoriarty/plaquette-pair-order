/-
FH.PC_Gam: **the clause `B_0 ≤ 1` of Input C.0 for the true starting family `F0B`** (`BLe_of`), and before it `Γ_Z ≤ e^{-Λ|Z|}` for every fixed `Λ` (`GZ_small`): (A25) and A.10(3) for the letters of Lemma A.5 of the plaquette data `D`, slope included, uniform in the even torus, the period and the footprint. `ε₀` depends on `D, κ, Λ` and a bound of `|τμ|` only.
The norms are bounded with a constant that is not computed (`mat_norms`), so the number `10^{-482}` of the text is not tested. No axioms, no `sorry`.
-/
import FH.PC_A5a
import FH.PC_A5b
import FH.PC_A9
import FH.AR_Count
import FH.HX_UG
import FH.PB_A7
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm FH.AR FH.PC.A8
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PC
open FH.PB (sitL sitL_ap)
section S
variable {D : Local} (hD : D.Good) {s : FHG.Shape} (hG : Gr4 (bfs (s := s)) bsn)
/-! ## norms of the letters -/
lemma dv {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {a b : ℝ} (hA : opN A ≤ a) (hB : opN B ≤ b) : opN (A * B) ≤ a * b :=
  (opN_mul _ _).trans (mul_le_mul hA hB (opN_nonneg _) ((opN_nonneg _).trans hA))
lemma qq_le (x : s.V) : opN (qq x : M1 s) ≤ 3 := (opN_emb x _).trans qd_le
include hD in
lemma QWQ_le (X : Finset s.V) (A : M1 s) : opN (D.QX X * A * D.QX X) ≤ opN A := by
  have := dv (dv (QX_le1 hD (X := X)) (le_refl (opN A))) (QX_le1 hD (X := X)); simpa using this
include hD in
lemma PP_le (X : Finset s.V) : opN (PP D s X) ≤ 1 := by
  have := dv ((opN_kl _).trans (PX_le1 hD (X := X))) ((opN_kr _).trans (PX_le1 hD (X := X))); simpa using this
include hD in
lemma QQ_le (X : Finset s.V) : opN (QQ' D s X) ≤ 2 := by
  unfold QQ'; have a := opN_sub (1 : M2 s) (PP D s X); have b := PP_le hD X; have c := opN_one (n := (s.V → Loc) × (s.V → Loc)); linarith
/-- bound for the letters of degree 2 -/
def K2 (D : Local) : ℝ := D.aStar⁻¹ * (2 * aA D) + D.aStar⁻¹ * (2 * (|D.v0| + 6 * |D.f|)) + 8
include hD in
lemma mat_le (ε : ℝ) (e0 : 0 < ε) (hor : Bool) (l : Lt s) :
    (l.deg = 1 → opN (l.mat D ε hor) ≤ (D.aStar * ε)⁻¹ * (2 * aN D)) ∧ (l.deg = 2 → opN (l.mat D ε hor) ≤ K2 D) ∧
    (3 ≤ l.deg → opN (l.mat D ε hor) ≤ (D.aStar * ε ^ 2)⁻¹ * ε ^ l.deg * (2 * opN (inn D l))) := by
  have a0 := aStar_pos hD; have n0 := aN0 D; have n1 := aA0 D
  have i0 : 0 ≤ D.aStar⁻¹ := inv_nonneg.2 a0.le
  have k1 : 0 ≤ D.aStar⁻¹ * (2 * aA D) := by positivity
  have k2 : 0 ≤ D.aStar⁻¹ * (2 * (|D.v0| + 6 * |D.f|)) := by positivity
  have na : ‖(D.aStar : ℂ)⁻¹‖ = D.aStar⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg a0.le]
  have bs : ∀ x, opN ((D.bF x)ᴴ : M1 s) ≤ 1 := fun x => (opN_star_le _).trans (bF_opN hD x)
  rcases l with a | p | e | p | p | p | p | p
  · refine ⟨fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num), fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    refine (opN_smul' _ _).trans ?_
    have e : ‖(-(D.aStar * ε)⁻¹ : ℂ)‖ = (D.aStar * ε)⁻¹ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    exact mul_le_mul_of_nonneg_left ((twl _).trans (mul_le_mul_of_nonneg_left ((QWQ_le hD _ _).trans (Wh_le a)) (by norm_num))) (by positivity)
  · refine ⟨fun h => absurd h (by unfold Lt.deg; norm_num), fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    refine (opN_smul' _ _).trans ?_
    rw [norm_neg, na]
    have := mul_le_mul_of_nonneg_left ((twl _).trans (mul_le_mul_of_nonneg_left ((QWQ_le hD (A2h D s p.1 p.2).1 _).trans (A2_le hD p)) (by norm_num))) i0
    unfold K2; linarith
  · refine ⟨fun h => absurd h (by unfold Lt.deg; norm_num), fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    refine (opN_smul' _ _).trans ?_
    rw [na]
    have ph : opN ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs e) + qq (bsn e)) : M1 s) ≤ |D.v0| + 6 * |D.f| := by
      have h1 := opN_add ((D.v0 : ℂ) • (1 : M1 s)) ((D.f : ℂ) • (qq (bfs e) + qq (bsn e)))
      have h2 := opN_smul' (D.v0 : ℂ) (1 : M1 s); have h3 := opN_smul' (D.f : ℂ) (qq (bfs e) + qq (bsn e) : M1 s)
      have h4 := opN_add (qq (bfs e) : M1 s) (qq (bsn e)); have h5 := qq_le (bfs e); have h6 := qq_le (bsn e)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2 h3
      have h7 := mul_le_mul_of_nonneg_left (opN_one (n := s.V → Loc)) (abs_nonneg D.v0)
      have h8 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add h5 h6)) (abs_nonneg D.f)
      linarith
    have := mul_le_mul_of_nonneg_left ((twl _).trans (mul_le_mul_of_nonneg_left ((QWQ_le hD (Xe s e) _).trans ph) (by norm_num))) i0
    unfold K2; linarith
  · refine ⟨fun h => absurd h (by unfold Lt.deg; norm_num), fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    refine (opN_smul' _ _).trans ?_
    rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    set h : M1 s := if p.2 then (D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ
    have h0 : opN ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) ≤ 1 := by have := dv (bs (bsn p.1)) (bF_opN hD (bfs p.1)); simpa using this
    have hh : opN h ≤ 1 := by
      show opN (if p.2 then _ else _) ≤ 1
      split_ifs; exacts [h0, (opN_star_le _).trans h0]
    have o1 := opN_one (n := (s.V → Loc) × (s.V → Loc))
    have r2 : opN (1 - l2 (D.PX (Xe s p.1)) : M2 s) ≤ 2 := by have := opN_sub (1 : M2 s) (l2 (D.PX (Xe s p.1))); have := (opN_kr _).trans (PX_le1 hD (X := Xe s p.1)); unfold l2 at *; linarith
    have r1 : opN (1 - l1 (D.PX (Xe s p.1)) : M2 s) ≤ 2 := by have := opN_sub (1 : M2 s) (l1 (D.PX (Xe s p.1))); have := (opN_kl _).trans (PX_le1 hD (X := Xe s p.1)); unfold l1 at *; linarith
    have q1 := dv ((opN_kl _).trans hh) r2; have q2 := dv ((opN_kr _).trans hh) r1
    have := opN_add (l1 h * (1 - l2 (D.PX (Xe s p.1)))) (l2 h * (1 - l1 (D.PX (Xe s p.1))))
    have : opN (l1 h * (1 - l2 (D.PX (Xe s p.1))) + l2 h * (1 - l1 (D.PX (Xe s p.1)))) ≤ 4 := this.trans (by have := add_le_add q1 q2; unfold l1 l2 at *; linarith)
    unfold K2; linarith
  · refine ⟨fun h => absurd h (by unfold Lt.deg; norm_num), fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    have c := FH.HX.U.Cxy_le hD (bsn p.1) (bfs p.1) (S := s.V)
    have k8 : (8:ℝ) ≤ K2 D := by unfold K2; linarith
    show opN (if p.1.1.2 = hor then _ else _) ≤ _
    split_ifs
    · have := dv (dv (QQ_le hD (Xe s p.1)) c) (QQ_le hD (Xe s p.1)); linarith
    · have := dv (dv (QQ_le hD (Xe s p.1)) ((opN_neg _).trans ((opN_star_le _).trans c))) (QQ_le hD (Xe s p.1)); linarith
    · rw [opN_zero']; linarith
  · refine ⟨fun h => absurd h (by unfold Lt.deg; norm_num), fun _ => ?_, fun h => absurd h (by unfold Lt.deg; norm_num)⟩
    have k8 : (8:ℝ) ≤ K2 D := by unfold K2; linarith
    have b1 : opN (two (if p.2 then (D.bF p.1)ᴴ else D.bF p.1 : M1 s)) ≤ 2 := by
      have := twl (if p.2 then (D.bF p.1)ᴴ else D.bF p.1 : M1 s)
      have w : opN (if p.2 then (D.bF p.1)ᴴ else D.bF p.1 : M1 s) ≤ 1 := by split_ifs; exacts [bs _, bF_opN hD _]
      linarith
    have := dv (dv (QQ_le hD {p.1}) b1) (QQ_le hD {p.1}); exact this.trans (by linarith)
  all_goals
    have z : ∀ n : ℕ, ‖(-(D.aStar * ε ^ 2)⁻¹ * ε ^ n : ℂ)‖ = (D.aStar * ε ^ 2)⁻¹ * ε ^ n := fun n => by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg e0.le]
    have kk : 0 ≤ K2 D := by unfold K2; linarith
  · set k := p.2.1.length + 2 * p.2.2.length + 1 with hk
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · show opN (if 3 ≤ k then _ else 0) ≤ _
      rw [if_neg (by have : k = 1 := h; omega), opN_zero']; positivity
    · show opN (if 3 ≤ k then _ else 0) ≤ _
      rw [if_neg (by have : k = 2 := h; omega), opN_zero']; exact kk
    · show opN (if 3 ≤ k then _ else 0) ≤ _
      rw [if_pos (show 3 ≤ k from h)]
      refine (opN_smul' _ _).trans ?_
      rw [z]; exact mul_le_mul_of_nonneg_left (twl _) (by positivity)
  · refine ⟨fun h => by exfalso; have : 2 * (p.2.length + 1) = 1 := h; omega, fun h => ?_, fun h => ?_⟩
    · show opN (if p.2.length = 0 then 0 else _) ≤ _
      rw [if_pos (by have : 2 * (p.2.length + 1) = 2 := h; omega), opN_zero']; exact kk
    · show opN (if p.2.length = 0 then 0 else _) ≤ _
      rw [if_neg (by have : 3 ≤ 2 * (p.2.length + 1) := h; omega)]
      refine (opN_smul' _ _).trans ?_
      rw [z]; exact mul_le_mul_of_nonneg_left (twl _) (by positivity)
/-- **the constant** -/
def KN (D : Local) : ℝ := 1 + 32 * D.aStar⁻¹ * aN D + 1046 * K2 D + (1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2)
include hD hG in
/-- **Lemma A.5(3),(4)**, incident norms, with one constant -/
theorem mat_norms (ε : ℝ) (e0 : 0 < ε) (hor : Bool) (x : s.V) (I : Finset (Lt s)) (h : ∀ l ∈ I, x ∈ l.X D) :
    ((∀ l ∈ I, l.deg = 1) → ∑ l ∈ I, opN (l.mat D ε hor) ≤ KN D / ε) ∧ ((∀ l ∈ I, l.deg = 2) → ∑ l ∈ I, opN (l.mat D ε hor) ≤ KN D) ∧
    ∀ n, 3 ≤ n → (∀ l ∈ I, l.deg = n) → ∑ l ∈ I, opN (l.mat D ε hor) ≤ KN D ^ n * ε ^ n / ε ^ 2 := by
  classical
  have a0 := aStar_pos hD; have n0 := aN0 D; have n1 := aA0 D; have m1 := MM1 D
  have i0 : 0 < D.aStar⁻¹ := inv_pos.2 a0
  have k0 : 0 ≤ K2 D := by unfold K2; positivity
  have e1 : (Edg (bfs (s := s)) bsn {x}).card ≤ 4 := by have := Edg_c hG {x}; simpa using this
  have xe : ∀ e : Bd s, x ∈ Xe s e → e ∈ Edg (bfs (s := s)) bsn {x} := fun e he => by
    by_contra k; exact Finset.disjoint_left.1 (Edg_dj k) he (Finset.mem_singleton_self x)
  refine ⟨fun hd => ?_, fun hd => ?_, fun n hn hd => ?_⟩
  · have c := cover I (tA {x}) (fun a => (.inl a : Lt s)) (fun l => opN (l.mat D ε hor)) (fun _ => opN_nonneg _) fun l hl hz => by
      have hx := h l hl; have d := hd l hl
      rcases l with a | a | a | a | a | a | a | a
      · exact ⟨a, mem_tA (Finset.not_disjoint_iff.2 ⟨x, hx, Finset.mem_singleton_self x⟩), rfl⟩
      iterate 5 · exact absurd d (by unfold Lt.deg; norm_num)
      · exfalso; apply hz; have d : a.2.1.length + 2 * a.2.2.length + 1 = 1 := d
        show opN (if 3 ≤ a.2.1.length + 2 * a.2.2.length + 1 then _ else 0) = 0
        rw [if_neg (by omega), opN_zero']
      · exfalso; have : 2 * (a.2.length + 1) = 1 := d; omega
    refine c.trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => (mat_le hD ε e0 hor (.inl a : Lt s)).1 rfl).trans ?_)
    rw [nsmul_eq_mul]
    have k : ((tA ({x} : Finset s.V)).card : ℝ) ≤ 16 := by have := tA_card hG {x}; rw [Finset.card_singleton, mul_one] at this; exact_mod_cast this
    calc _ ≤ 16 * ((D.aStar * ε)⁻¹ * (2 * aN D)) := mul_le_mul_of_nonneg_right k (by positivity)
      _ = 32 * D.aStar⁻¹ * aN D / ε := by rw [mul_inv]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold KN; have : 0 ≤ 1046 * K2 D := by positivity
                                              have : 0 ≤ (1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) := by positivity
                                              linarith) e0.le
  · let T : Finset (Lt s) := (tP {x}).image (fun a => (.inr (.inl a) : Lt s)) ∪ ((Edg bfs bsn {x}).image (fun a => (.inr (.inr (.inl a)) : Lt s)) ∪
      (((Edg bfs bsn {x}) ×ˢ (Finset.univ : Finset Bool)).image (fun a => (.inr (.inr (.inr (.inl a))) : Lt s)) ∪ (((Edg bfs bsn {x}) ×ˢ (Finset.univ : Finset Bool)).image (fun a => (.inr (.inr (.inr (.inr (.inl a)))) : Lt s)) ∪
        (({x} : Finset s.V) ×ˢ (Finset.univ : Finset Bool)).image (fun a => (.inr (.inr (.inr (.inr (.inr (.inl a))))) : Lt s)))))
    have Td : ∀ l ∈ T, l.deg = 2 := fun l hl => by
      simp only [T, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have Tc : T.card ≤ 1046 := by
      have c1 := (Finset.card_image_le (s := tP {x}) (f := fun a => (.inr (.inl a) : Lt s))).trans (tP_card hG {x})
      have c2 := (Finset.card_image_le (s := Edg bfs bsn {x}) (f := fun a => (.inr (.inr (.inl a)) : Lt s))).trans e1
      have p1 : ((Edg (bfs (s := s)) bsn {x}) ×ˢ (Finset.univ : Finset Bool)).card ≤ 8 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; omega
      have c3 := (Finset.card_image_le (s := (Edg bfs bsn {x}) ×ˢ (Finset.univ : Finset Bool)) (f := fun a => (.inr (.inr (.inr (.inl a))) : Lt s))).trans p1
      have c4 := (Finset.card_image_le (s := (Edg bfs bsn {x}) ×ˢ (Finset.univ : Finset Bool)) (f := fun a => (.inr (.inr (.inr (.inr (.inl a)))) : Lt s))).trans p1
      have c5 := (Finset.card_image_le (s := ({x} : Finset s.V) ×ˢ (Finset.univ : Finset Bool)) (f := fun a => (.inr (.inr (.inr (.inr (.inr (.inl a))))) : Lt s)))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_singleton] at c5
      rw [Finset.card_singleton] at c1
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add c1 ((Finset.card_union_le _ _).trans (Nat.add_le_add c2 ((Finset.card_union_le _ _).trans (Nat.add_le_add c3 ((Finset.card_union_le _ _).trans (Nat.add_le_add c4 c5))))))).trans (by norm_num))
    have c := cover I T id (fun l => opN (l.mat D ε hor)) (fun _ => opN_nonneg _) fun l hl hz => by
      refine ⟨l, ?_, rfl⟩
      have hx := h l hl; have d := hd l hl
      simp only [T, Finset.mem_union, Finset.mem_image]
      rcases l with a | a | a | a | a | a | a | a
      · exact absurd d (by unfold Lt.deg; norm_num)
      · refine Or.inl ⟨a, mem_tP (fun k => hz ?_) (Finset.not_disjoint_iff.2 ⟨x, hx, Finset.mem_singleton_self x⟩), rfl⟩
        show opN (_ • two (D.QX _ * (A2h D s a.1 a.2).2 * D.QX _)) = 0
        rw [k, mul_zero, zero_mul, ← FH.PB.twoL_ap, map_zero, smul_zero, opN_zero']
      · exact Or.inr (Or.inl ⟨a, xe a hx, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, Finset.mem_product.2 ⟨xe a.1 hx, Finset.mem_univ _⟩, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, Finset.mem_product.2 ⟨xe a.1 hx, Finset.mem_univ _⟩, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, Finset.mem_product.2 ⟨Finset.mem_singleton.2 (Finset.mem_singleton.1 hx).symm, Finset.mem_univ _⟩, rfl⟩)))
      · exfalso; apply hz; have d : a.2.1.length + 2 * a.2.2.length + 1 = 2 := d
        show opN (if 3 ≤ a.2.1.length + 2 * a.2.2.length + 1 then _ else 0) = 0
        rw [if_neg (by omega), opN_zero']
      · exfalso; apply hz; have d : 2 * (a.2.length + 1) = 2 := d
        show opN (if a.2.length = 0 then 0 else _) = 0
        rw [if_pos (by omega), opN_zero']
    refine c.trans ((Finset.sum_le_card_nsmul _ _ _ fun l hl => (mat_le hD ε e0 hor l).2.1 (Td l hl)).trans ?_)
    rw [nsmul_eq_mul]
    have k : (T.card : ℝ) ≤ 1046 := by exact_mod_cast Tc
    refine (mul_le_mul_of_nonneg_right k k0).trans ?_
    have : 0 ≤ 32 * D.aStar⁻¹ * aN D := by positivity
    have : 0 ≤ (1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) := by positivity
    unfold KN; linarith
  · have c := inn_sum hD hG n x I h hd
    have f : ∑ l ∈ I, opN (l.mat D ε hor) ≤ (D.aStar * ε ^ 2)⁻¹ * ε ^ n * 2 * ∑ l ∈ I, opN (inn D l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have := (mat_le hD ε e0 hor l).2.2 (by rw [hd l hl]; exact hn); rw [hd l hl] at this; linarith
    have b1 : 1 ≤ 1 + 2 * D.aStar⁻¹ := by linarith
    have g : (2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) ^ n ≤ KN D ^ n := by
      calc _ ≤ (1 + 2 * D.aStar⁻¹) ^ n * (8 * MM0 D ^ 2) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc _ ≤ (1 + 2 * D.aStar⁻¹) ^ 1 := by rw [pow_one]; linarith
              _ ≤ _ := pow_le_pow_right₀ b1 (by omega)
        _ = ((1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2)) ^ n := (mul_pow _ _ _).symm
        _ ≤ _ := by
            refine pow_le_pow_left₀ (by positivity) ?_ n
            have : 0 ≤ 32 * D.aStar⁻¹ * aN D := by positivity
            unfold KN; linarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 1046) k0]
    calc _ ≤ (D.aStar * ε ^ 2)⁻¹ * ε ^ n * 2 * (8 * MM0 D ^ 2) ^ n := f.trans (mul_le_mul_of_nonneg_left c (by positivity))
      _ = ((2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) ^ n) * (ε ^ n / ε ^ 2) := by rw [mul_inv]; ring
      _ ≤ KN D ^ n * (ε ^ n / ε ^ 2) := mul_le_mul_of_nonneg_right g (by positivity)
      _ = _ := by ring
end S
/-! ## the site basis does not change norms -/
section iso
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
lemma nrm_sq (v : m → ℂ) : ((FH.A.nrm v) ^ 2 : ℂ) = star v ⬝ᵥ v := by
  unfold FH.A.nrm
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ m)
  refine Eq.trans ?_ (this.symm.trans ?_)
  · simp
  · rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
lemma nrm_iso {U : Matrix m n ℂ} (h : Uᴴ * U = 1) (w : n → ℂ) : FH.A.nrm (U *ᵥ w) = FH.A.nrm w := by
  have e : ((FH.A.nrm (U *ᵥ w)) ^ 2 : ℂ) = (FH.A.nrm w) ^ 2 := by
    rw [nrm_sq, nrm_sq, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
  have e' : (FH.A.nrm (U *ᵥ w)) ^ 2 = (FH.A.nrm w) ^ 2 := by exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e'
lemma ople_op (A : Matrix n n ℂ) : FH.A.OpLe A (opN A) := ⟨opN_nonneg A, fun v => by
  have := (LinearMap.toContinuousLinearMap (toEuclideanLin A)).le_opNorm (WithLp.toLp 2 v)
  exact this⟩
end iso
section Y
variable {D : Local} (hD : D.Good) (b : SBas D)
lemma sit_ople (s : FHG.Shape) (A : M2 s) : FH.A.OpLe (sit b s A) (opN A) := ⟨opN_nonneg A, fun v => by
  have h1 : (Um b s)ᴴ * Um b s = 1 := Um2 b s
  have h2 : ((Um b s)ᴴ)ᴴ * (Um b s)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact Um1 b s
  unfold sit; rw [← mulVec_mulVec, ← mulVec_mulVec, nrm_iso h1]
  exact ((ople_op A).2 _).trans_eq (by rw [nrm_iso h2])⟩
lemma ople_mono {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {a c : ℝ} (h : FH.A.OpLe A a) (hc : a ≤ c) : FH.A.OpLe A c :=
  ⟨h.1.trans hc, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
lemma ople_zero {n : Type} [Fintype n] [DecidableEq n] : FH.A.OpLe (0 : Matrix n n ℂ) 0 := ⟨le_rfl, fun v => by rw [zero_mulVec]; unfold FH.A.nrm; simp⟩
/-- restriction to standard labels -/
lemma loc_ople {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} (i : Y.ι) {m : (S → Y.Λ) → (S → Y.Λ) → ℂ} {c : ℝ} (h : FH.A.OpLe (Matrix.of m) c) : FH.A.OpLe (locM i m) c := by
  classical
  let d : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := diagonal fun β => if std Y (Y.X i) β = β then 1 else 0
  have hd : FH.A.OpLe d 1 := ople_mono (ople_op d) (opN_dg _ zero_le_one fun β => by split_ifs <;> simp)
  have e : locM i m = d * Matrix.of m * d := by
    ext β α; simp only [d, mul_diagonal, diagonal_mul, Matrix.of_apply]; unfold locM
    by_cases h1 : std Y (Y.X i) β = β <;> by_cases h2 : std Y (Y.X i) α = α <;> simp [h1, h2]
  rw [e]; have := (hd.mul h).mul hd; simpa using this
variable (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
local notation "𝐘" => Ysy b ε hor d
/-- norms of `m0`, `m1` -/
def nc (D : Local) (ε : ℝ) (hor : Bool) (d : ℕ) (k : Bool) (l : Lt (FHG.tor d)) : ℝ := if l.skew = k then D.τ * Real.exp (ysF * l.deg) * opN (l.mat D ε hor) else 0
lemma nc_add (l : Lt (FHG.tor d)) : nc D ε hor d false l + nc D ε hor d true l = D.τ * Real.exp (ysF * l.deg) * opN (l.mat D ε hor) := by
  unfold nc; cases l.skew <;> simp
include hD in
lemma nc_ople (l : (𝐘).ι) : FH.A.OpLe (locM l ((𝐘).m0 l)) (nc D ε hor d false l) ∧ FH.A.OpLe (locM l ((𝐘).m1 l)) (nc D ε hor d true l) := by
  have t0 := hD.τpos
  have k : FH.A.OpLe (((D.τ * Real.exp (ysF * Lt.deg l) : ℝ) : ℂ) • sit b (FHG.tor d) (Lt.mat D ε hor l)) (D.τ * Real.exp (ysF * Lt.deg l) * opN (Lt.mat D ε hor l)) := ople_smul (sit_ople b _ _) (by positivity)
  constructor
  · refine loc_ople (Y := 𝐘) l ?_
    unfold nc
    cases h : Lt.skew l
    · rw [if_pos rfl]; convert k using 1
      ext β α; show (if Lt.skew l then (0:ℂ) else _) = _; rw [h, if_neg Bool.false_ne_true]; rfl
    · rw [if_neg (by simp)]
      have e : (Matrix.of ((𝐘).m0 l) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ) = 0 := by ext β α; show (if Lt.skew l then (0:ℂ) else _) = _; rw [h, if_pos rfl]; rfl
      exact e.symm ▸ ople_zero
  · refine loc_ople (Y := 𝐘) l ?_
    unfold nc
    cases h : Lt.skew l
    · rw [if_neg (by simp)]
      have e : (Matrix.of ((𝐘).m1 l) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ) = 0 := by ext β α; show (if Lt.skew l then _ else (0:ℂ)) = _; rw [h, if_neg Bool.false_ne_true]; rfl
      exact e.symm ▸ ople_zero
    · rw [if_pos rfl]; convert k using 1
      ext β α; show (if Lt.skew l then _ else (0:ℂ)) = _; rw [h, if_pos rfl]; rfl
/-! ## sets of the letters -/
lemma nst_card {s : FHG.Shape} (B : As s) (l1 : List (At s)) (l2 : List (At s × At s)) : (nst D s B l1 l2).1.card ≤ B.1.card + 2 * l1.length + 4 * l2.length := by
  have a := fo_card (F := fun a : At s => (XA s a, SA D s a)) (k := 2) (fun a => g2c a.1) l1 B
  have c := fo_card (F := S2h D s) (k := 4) (fun p => A2_card p) l2 (fo (fun a : At s => (XA s a, SA D s a)) l1 B)
  have e : (nst D s B l1 l2).1.card = (fo (S2h D s) l2 (fo (fun a : At s => (XA s a, SA D s a)) l1 B)).1.card := rfl
  omega
lemma fo_sub {s : FHG.Shape} {J : Type} (F : J → As s) : ∀ (l : List J) (B : As s), B.1 ⊆ (fo F l B).1
  | [], B => subset_rfl
  | j :: l, B => (Finset.subset_union_right (s₁ := (F j).1)).trans (fo_sub F l (FH.PA.br s (F j) B))
lemma nst_sub {s : FHG.Shape} (B : As s) (l1 : List (At s)) (l2 : List (At s × At s)) : B.1 ⊆ (nst D s B l1 l2).1 :=
  (fo_sub (fun a : At s => (XA s a, SA D s a)) l1 B).trans (fo_sub (S2h D s) l2 _)
lemma X_facts {s : FHG.Shape} (l : Lt s) : (l.X D).Nonempty ∧ (l.X D).card ≤ 2 * l.deg ∧ 1 ≤ l.deg := by
  rcases l with a | p | e | p | p | p | p | p
  · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, g2c a.1, le_rfl⟩
  · exact ⟨⟨bfs p.1.1, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩, A2_card p, by unfold Lt.deg; norm_num⟩
  · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, (g2c e).trans (by unfold Lt.deg; norm_num), by unfold Lt.deg; norm_num⟩
  · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, (g2c p.1).trans (by unfold Lt.deg; norm_num), by unfold Lt.deg; norm_num⟩
  · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, (g2c p.1).trans (by unfold Lt.deg; norm_num), by unfold Lt.deg; norm_num⟩
  · exact ⟨⟨_, Finset.mem_singleton_self _⟩, (Finset.card_singleton _).le.trans (by unfold Lt.deg; norm_num), by unfold Lt.deg; norm_num⟩
  · have c := nst_card (D := D) (B1 D p.1 p.2.1.length) p.2.1 p.2.2
    have c2 : (B1 D p.1 p.2.1.length).1.card ≤ 2 := g2c p.1.1
    refine ⟨⟨bfs p.1.1, nst_sub (B1 D p.1 p.2.1.length) p.2.1 p.2.2 (Finset.mem_insert_self _ _)⟩, ?_, Nat.le_add_left _ _⟩
    show (nst D s (B1 D p.1 p.2.1.length) p.2.1 p.2.2).1.card ≤ 2 * (p.2.1.length + 2 * p.2.2.length + 1); omega
  · set B : As s := ((A2h D s p.1.1 p.1.2).1, D.offX (A2h D s p.1.1 p.1.2).1 (A2h D s p.1.1 p.1.2).2)
    have c := nst_card (D := D) B [] p.2
    have c2 : B.1.card ≤ 4 := A2_card p.1
    refine ⟨⟨bfs p.1.1.1, nst_sub B [] p.2 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩, ?_, by show 1 ≤ 2 * (p.2.length + 1); omega⟩
    show (nst D s B [] p.2).1.card ≤ 2 * (2 * (p.2.length + 1)); rw [List.length_nil] at c; omega
/-! ## smallness -/
variable (P : Params) (J : ℕ) [NeZero J]
set_option maxHeartbeats 2000000 in
include hD in
/-- **`Γ_Z ≤ e^{-Λ|Z|}` for the true letters**: `ε₀` after `D, κ, Λ` and a bound `m₀` of `|τμ|`; before the torus, the period, `Z`, the axis -/
theorem GZ_small {κ Λ m₀ : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hm : 0 ≤ m₀) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (P : Params), |P.τ * P.μ| ≤ m₀ → ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d →
    ∀ Z : Finset (Sl d × Fin J), Z.Nonempty → GZ b ε P hor d J κ Z ≤ ENNReal.ofReal (Real.exp (-(Λ * Z.card))) := by
  have t0 := hD.τpos; have as := aStar_pos hD
  have K1 : 1 ≤ KN D := by
    have := aN0 D; have := aA0 D; have : 0 ≤ D.aStar⁻¹ := (inv_pos.2 as).le
    have : 0 ≤ K2 D := by unfold K2; positivity
    have : 0 ≤ (1 + 2 * D.aStar⁻¹) * (8 * MM0 D ^ 2) := by positivity
    have : 0 ≤ 32 * D.aStar⁻¹ * aN D := by positivity
    unfold KN; linarith
  have g0 : 0 < D.g := by unfold Local.g; positivity
  set L' := Λ + 16 * Real.log 2 + 1 with hL'
  have L0 : 0 ≤ L' := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); rw [hL']; linarith
  set ex := Real.exp (2 * (L' + 2 * κ) + κ * 18) with hex
  have ex0 : 0 < ex := Real.exp_pos _
  set K := 2 * KN D with hK
  have K0 : 1 ≤ K := by rw [hK]; linarith
  set Q := 2 ^ 20 * ex * K + 2 ^ 40 * ex ^ 2 * K with hQ
  set W := 2 ^ 20 * ex * K with hW
  have Q0 : 0 < Q := by positivity
  have W0 : 0 < W := by positivity
  set C := L' + 2 * κ + κ * 18 + 1 + 6 * m₀ with hC
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨min 1 (min (D.g / (4 * Q)) (min (1 / (2 * W)) (min (1 / (2 * D.τ * W ^ 3)) (7 * (D.τ * D.g) / (16 * C))))), by positivity, fun ε e0 he P hP hor d J _ _ hev hd Z hZ => ?_⟩
  obtain ⟨h1, h⟩ := le_min_iff.1 he; obtain ⟨h2, h⟩ := le_min_iff.1 h; obtain ⟨h3, h⟩ := le_min_iff.1 h; obtain ⟨h4, h5⟩ := le_min_iff.1 h
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4 h5
  have ok : (FHG.tor d).Ok := by unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor d).per = true from rfl)]; exact ⟨hev, hev, hd, hd⟩
  have hG := gr_ok ok
  haveI : Nonempty (FHG.tor d).V := ⟨(⟨0, by show 0 < d; omega⟩, ⟨0, by show 0 < d; omega⟩)⟩
  have ep : ∀ n : ℕ, Real.exp (ysF * n) ≤ 2 ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
    refine (show Real.exp ysF ≤ Real.exp (Real.log 2) from Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log (by norm_num))
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); unfold ysF; norm_num at this ⊢; linarith
  have sm : ∀ (n : ℕ) (I : Finset (Lt (FHG.tor d))), (∀ l ∈ I, l.deg = n) → ∀ B, ∑ l ∈ I, opN (l.mat D ε hor) ≤ B → 0 ≤ B →
      ∑ l ∈ I, (nc D ε hor d false l + nc D ε hor d true l) ≤ D.τ * 2 ^ n * B := fun n I hI B hB B0 => by
    have : ∑ l ∈ I, (nc D ε hor d false l + nc D ε hor d true l) = D.τ * Real.exp (ysF * n) * ∑ l ∈ I, opN (l.mat D ε hor) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by rw [nc_add, hI l hl]
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ep n) t0.le) hB (Finset.sum_nonneg fun _ _ => opN_nonneg _) (by positivity)
  have nm := fun x I h => mat_norms hD hG ε e0 hor x I h
  have E2 : 0 < ε ^ 2 := by positivity
  have gt0 : 0 < gtF D ε := by unfold gtF; positivity
  have main := gam_small (Y := Ysy b ε hor d) (M := J) (Z := Z) (hZ := hZ) (hM := Nat.pos_of_ne_zero (NeZero.ne J))
    (fun l => (X_facts (D := D) l).1) (fun l => (X_facts (D := D) l).2.1) (fun l => (X_facts (D := D) l).2.2)
    (by
      have : Fintype.card b.Λ = Fintype.card (Loc × Loc) := Fintype.card_congr b.cardE
      show Fintype.card b.Λ ≤ 2 ^ 16
      rw [this, Fintype.card_prod]; simp [Loc, LMode, ZMod.card])
    (by
      show (Finset.univ.filter fun l : b.Λ => b.succ l = true).card = 4
      have : (Finset.univ.filter fun l : b.Λ => b.succ l = true) = Finset.univ.image b.lab := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; unfold SBas.succ; rw [decide_eq_true_iff]
      rw [this, Finset.card_image_of_injective _ b.lab_inj]; rfl)
    (fun l hl β α h => by
      refine sand_of b (FHG.tor d) hD ε hor l hl (β := β) (α := α) fun k => ?_
      rcases h with h | h
      · apply h; show (if Lt.skew l then (0:ℂ) else _ * sit b (FHG.tor d) (Lt.mat D ε hor l) β α) = 0; rw [k, mul_zero, ite_self]
      · apply h; show (if Lt.skew l then _ * sit b (FHG.tor d) (Lt.mat D ε hor l) β α else (0:ℂ)) = 0; rw [k, mul_zero, ite_self])
    (μ := P.τ * P.μ) (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (q := gtF D ε / 2) (cc := 1) (Λ := L') (B1 := D.τ * K / ε) (B2 := D.τ * (2 * K)) (B := fun n => D.τ * K ^ n * ε ^ n / ε ^ 2)
    hκ (by norm_num) one_pos (by positivity) zero_le_one L0 (nc_ople hD b ε hor d)
    (fun x I hx hI => (sm 1 I hI _ ((nm x I hx).1 hI) (by positivity)).trans_eq (by rw [hK]; ring))
    (fun x I hx hI => (sm 2 I hI _ ((nm x I hx).2.1 hI) (by positivity)).trans_eq (by rw [hK]; ring))
    (fun x n hn I hx hI => (sm n I hI _ ((nm x I hx).2.2 n hn hI) (by positivity)).trans_eq (by dsimp only; rw [hK, mul_pow]; ring))
    hex (by positivity) (by positivity)
    (by
      have a1 : 2 ^ 20 * ex * (D.τ * K / ε) + 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) ≤ D.τ * (2 * Q) / ε / 2 + D.τ * (2 * Q) / ε / 2 := by
        have z1 : 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) ≤ 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) / ε := le_div_self (by positivity) e0 h1
        have z2 : 2 ^ 20 * ex * (D.τ * K / ε) = D.τ * (2 ^ 20 * ex * K) / ε := by ring
        have z3 : 2 ^ 40 * ex ^ 2 * (D.τ * (2 * K)) / ε = 2 * (D.τ * (2 ^ 40 * ex ^ 2 * K) / ε) := by ring
        have z4 : D.τ * (2 * Q) / ε / 2 = D.τ * (2 ^ 20 * ex * K) / ε + D.τ * (2 ^ 40 * ex ^ 2 * K) / ε := by rw [hQ]; ring
        have z5 : 0 ≤ D.τ * (2 ^ 20 * ex * K) / ε := by positivity
        rw [z2, z4]; linarith
      refine a1.trans ?_
      rw [add_halves]; unfold gtF
      rw [div_le_iff₀ e0]
      have : D.τ * D.g / ε ^ 2 / 2 * ε = D.τ * D.g / ε / 2 := by field_simp
      rw [this, le_div_iff₀ (by norm_num), le_div_iff₀ e0]
      nlinarith [mul_le_mul_of_nonneg_left h2 t0.le]) ?_ ?_
  · refine main.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
    rw [hL']; ring
  · -- the geometric series
    have r1 : W * ε ≤ 1 / 2 := by linarith
    have t : ∀ n : ℕ, 2 ^ (10 * (2 * (n + 3))) * ex ^ (n + 3) * (D.τ * K ^ (n + 3) * ε ^ (n + 3) / ε ^ 2) = D.τ * W ^ 3 * ε * (W * ε) ^ n := fun n => by
      rw [hW, show 10 * (2 * (n + 3)) = 20 * (n + 3) by ring, pow_mul]; field_simp; ring
    simp only [t]
    have hs : HasSum (fun n : ℕ => D.τ * W ^ 3 * ε * (W * ε) ^ n) (D.τ * W ^ 3 * ε * (1 - W * ε)⁻¹) := (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 : (1 - W * ε)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc _ ≤ D.τ * W ^ 3 * ε * 2 := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ ≤ 1 := by linarith
  · -- the gap
    intro l hl
    have hl : b.succ l = false := hl
    have eg := en_gap b (FHG.tor d) hD l hl
    show _ ≤ (if b.succ l then 0 else D.τ * (b.en l / (D.aStar * ε ^ 2)) - 6 * ysF) - P.τ * P.μ * b.q l
    rw [if_neg (by simp [hl])]
    have g1 : gtF D ε ≤ D.τ * (b.en l / (D.aStar * ε ^ 2)) := by
      unfold gtF Local.g
      calc _ = D.τ * (0.018 / (D.aStar * ε ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have q1 : P.τ * P.μ * b.q l ≤ 6 * m₀ := by
      refine (le_abs_self _).trans ?_; rw [abs_mul]
      have := mul_le_mul hP (q_le b l) (abs_nonneg _) hm; linarith
    have g2 : 16 / 7 * C ≤ gtF D ε := by
      unfold gtF; rw [le_div_iff₀ E2]
      have : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_left e0.le h1) C0.le
      linarith
    unfold ysF; rw [div_one]
    have : C = L' + 2 * κ + κ * 18 + 1 + 6 * m₀ := hC
    linarith
/-! ## `B_0 ≤ 1` -/
lemma md {n a a' : ℕ} [NeZero n] (h : a < n) (h' : a' < n) (e : (((a : ℤ) + 1) % n).toNat = (((a' : ℤ) + 1) % n).toNat) : a = a' := by
  have n0 : (0:ℤ) < n := by omega
  have p1 := Int.emod_nonneg ((a:ℤ)+1) n0.ne'; have p2 := Int.emod_nonneg ((a':ℤ)+1) n0.ne'
  have e' : ((a : ℤ) + 1) % n = ((a' : ℤ) + 1) % n := by omega
  have e2 : (a : ℤ) % n = (a' : ℤ) % n := by have := Int.emod_emod_of_dvd; exact (Int.emod_add_cancel_right 1).1 e'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e2; exact_mod_cast e2
lemma md0 {n a : ℕ} (h : a < n) : ((a : ℤ) % n).toNat = a := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
lemma nxt_inj (k : Fin 3) : Function.Injective fun c : Sl d × Fin J => (nxt (d := d) (J := J) c k : Sl d × Fin J) := by
  rintro ⟨⟨x, y⟩, j⟩ ⟨⟨x', y'⟩, j'⟩ h
  have h : (nxt (d := d) (J := J) ((x, y), j) k : (Fin d × Fin d) × Fin J) = nxt (d := d) (J := J) ((x', y'), j') k := h
  unfold nxt at h
  fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_ne_zero, if_true, if_false, Fin.reduceEq, Prod.mk.injEq, PA.tp, PA.tj, Fin.mk.injEq] at h
  · obtain ⟨⟨a, c⟩, e⟩ := h
    have a := md x.2 x'.2 a; rw [md0 y.2, md0 y'.2] at c
    rw [Fin.ext a, Fin.ext c, e]
  · obtain ⟨⟨a, c⟩, e⟩ := h
    have c := md y.2 y'.2 c; rw [md0 x.2, md0 x'.2] at a
    rw [Fin.ext a, Fin.ext c, e]
  · obtain ⟨⟨a, c⟩, e⟩ := h
    have e := md j.2 j'.2 e
    rw [a, c, Fin.ext e]
/-- at most 6 neighbours: the count of A.10(3) holds on the cell graph of `F0B` -/
theorem count_cells : FH.A.Hist.CountConn (cadj (nbS d) J true) := by
  classical
  haveI : Nonempty (Sl d × Fin J) := ⟨((⟨0, NeZero.pos d⟩, ⟨0, NeZero.pos d⟩), ⟨0, NeZero.pos J⟩)⟩
  let f : Fin 3 → Sl d × Fin J → Sl d × Fin J := fun k c => nxt (d := d) (J := J) c k
  let nb : Sl d × Fin J → Fin 6 → Sl d × Fin J := fun c t => if h : (t : ℕ) < 3 then f ⟨t, h⟩ c else Function.invFun (f ⟨(t : ℕ) - 3, by omega⟩) c
  refine countConn nb (fun a c h => ?_) fun a c h => ?_
  · obtain ⟨k, e⟩ := (FH.PB.cadj_iff d J a c).1 h
    exact (FH.PB.cadj_iff d J c a).2 ⟨k, e.symm⟩
  · obtain ⟨k, e | e⟩ := (FH.PB.cadj_iff d J a c).1 h
    · exact ⟨⟨k, by omega⟩, by show dite _ _ _ = _; rw [dif_pos (show (k : ℕ) < 3 from k.2)]; exact e⟩
    · refine ⟨⟨(k : ℕ) + 3, by omega⟩, ?_⟩
      show dite _ _ _ = _
      rw [dif_neg (show ¬ (k : ℕ) + 3 < 3 by omega)]
      have e' : f k c = a := e
      have : (⟨(k : ℕ) + 3 - 3, by omega⟩ : Fin 3) = k := Fin.ext (by simp)
      show Function.invFun (f ⟨(k : ℕ) + 3 - 3, _⟩) a = c
      rw [this, ← e']; exact Function.leftInverse_invFun (nxt_inj d J k) c
include hD in
/-- **`B_0 ≤ 1` (clause `B` of Input C.0) for the true starting family**, for every fixed `λ₀`, with `ε₀` before the torus, the period, the slope (bounded), the axis and the source `g` -/
theorem BLe_of (c : FH.C.Cst) (hκ : 0 ≤ c.κ) (lam0 m₀ : ℝ) (hm : 0 ≤ m₀) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (P : Params), |P.τ * P.μ| ≤ m₀ → ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d →
    ∀ g : ℝ, FH.C.BLe c (FH.PB.F0B b ε P hor d J c.κ g) lam0 1 := by
  obtain ⟨ε₀, h0, h⟩ := GZ_small hD b hκ (Λ := max 0 (lam0 + Real.log 38)) (le_max_left _ _) hm
  refine ⟨ε₀, h0, fun ε e0 he P hP hor d J _ _ hev hd g z T hT => ?_⟩
  classical
  have hh := h ε e0 he P hP hor d J hev hd
  let Γ : Finset (Sl d × Fin J) → ℝ := fun Z => if Z.Nonempty then (GZ b ε P hor d J c.κ Z).toReal else 0
  have hΓ : ∀ Z, Γ Z ≤ Real.exp (-(max 0 (lam0 + Real.log 38) * Z.card)) := fun Z => by
    show (if _ then _ else _) ≤ _
    split_ifs with k
    · exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hh Z k)
    · exact (Real.exp_pos _).le
  have tr : ∑ a ∈ T, ((FH.PB.F0B b ε P hor d J c.κ g).lab a).book c.c₀ * Real.exp (lam0 * ((FH.PB.F0B b ε P hor d J c.κ g).lab a).m) = ∑ Z ∈ T.image Subtype.val, Γ Z * Real.exp (lam0 * Z.card) := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have b1 : ((FH.PB.F0B b ε P hor d J c.κ g).lab a).book c.c₀ = (GZ b ε P hor d J c.κ a.1).toReal := by
      have : ((FH.PB.F0B b ε P hor d J c.κ g).lab a).fsum = 0 := by unfold FH.C.Label.fsum; exact Finset.sum_of_isEmpty (ι := Empty) _
      unfold FH.C.Label.book; rw [this, mul_zero, neg_zero, Real.exp_zero, mul_one]; rfl
    rw [b1]; congr 1; exact (if_pos a.2.1).symm
  rw [tr]
  obtain ⟨p, o⟩ := z
  have mem : ∀ Z ∈ T.image Subtype.val, FH.A.Hist.CConn (cadj (nbS d) J true) Z ∧ (((p, o) : RC d J) ∈ SZr d J Z) := fun Z hZ => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hZ; exact ⟨a.2.2.1, hT a ha⟩
  refine FH.A.Hist.A_10_3 (cadj (nbS d) J true) (count_cells d J) Γ hΓ (le_max_right _ _) p (match o with | none => p | some k => nxt p k) _ fun Z hZ => ⟨(mem Z hZ).1, ?_⟩
  have m := (mem Z hZ).2
  unfold SZr at m; rw [Finset.mem_filter] at m
  cases o with
  | none => exact Or.inl m.2
  | some k => exact m.2
end Y
end FH.PC
#print axioms FH.PC.mat_norms
#print axioms FH.PC.GZ_small
#print axioms FH.PC.BLe_of
