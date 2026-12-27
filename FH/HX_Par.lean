/-
FH.HX_Par: parity of one plaquette, and the diagonal part of the second order (Lemma A.4(1)) in the matrices of FH.I_Model:
`P A₂(e,e') P = 0` for `e ≠ e'`, and `P A₂(e,e) P = φ_e P_e + J (b†b + h.c.)`.
-/
import FH.HX_Two

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
open FH.AR (Gr)

section G
variable {n : Type} [Fintype n] [DecidableEq n]
lemma gr1 {n : Type} [Fintype n] [DecidableEq n] {T A : Matrix n n ℂ} : Gr T 1 A ↔ A * T = T * A := by unfold FH.AR.Gr; rw [one_smul]
lemma alg_n {N M B C p q : Matrix n n ℂ} (a1 : N * p = B) (a2 : p * N = B) (b1 : M * q = C) (b2 : q * M = C) (h1 : B * p = B) (h2 : C * q = C)
    (h : p * q = q * p) (c1 : M * p = p * M) (c2 : N * q = q * N) : (N + M) * (p * q) = (B + C) * (p * q) ∧ p * q * (N + M) = (N + M) * (p * q) := by
  have e1 : N * (p * q) = B * q := by rw [← mul_assoc, a1]
  have e2 : M * (p * q) = C * p := by rw [h, ← mul_assoc, b1]
  have e3 : B * (p * q) = B * q := by rw [← mul_assoc, h1]
  have e4 : C * (p * q) = C * p := by rw [h, ← mul_assoc, h2]
  have e5 : p * q * N = B * q := by rw [mul_assoc, ← c2, ← mul_assoc, a2]
  have e6 : p * q * M = C * p := by rw [mul_assoc, b2, ← b1, ← mul_assoc, ← c1, mul_assoc, h, ← mul_assoc]
  exact ⟨by rw [add_mul, add_mul, e1, e2, e3, e4], by rw [mul_add, add_mul, e1, e2, e5, e6]⟩
lemma gr_star {T A : Matrix n n ℂ} {s : ℂ} (hT : Tᴴ = T) (hs : s * s = 1) (hr : star s = s) (h : Gr T s A) : Gr T s Aᴴ := by
  unfold FH.AR.Gr at *
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, hT, hr] at this
  rw [this, smul_smul, hs, one_smul]
end G

section S
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {D : Local}
def zl : Matrix Loc Loc ℂ := diagonal fun s => sgn (nocc s)
/-- `(-1)^{number of electrons at z}` -/
def Zz (z : S) : Matrix (S → Loc) (S → Loc) ℂ := emb z zl
lemma zl_star : zlᴴ = zl := by unfold zl; rw [diagonal_conjTranspose]; congr 1; funext s; simp [sgn]
lemma Zz_star (z : S) : (Zz z)ᴴ = Zz z := by unfold Zz; rw [emb_star, zl_star]
lemma cl_z (m : LMode) : cLoc m * zl = (-1:ℂ) • (zl * cLoc m) := by
  ext s s'; unfold zl; rw [mul_diagonal, Matrix.smul_apply, diagonal_mul]
  by_cases h : cLoc m s s' = 0
  · rw [h]; simp
  · rw [cl_n h]; unfold sgn; rw [pow_succ, smul_eq_mul]; ring
lemma JW_Z (x z : S) : JW o x * Zz z = Zz z * JW o x := by
  have : ∃ f, (Zz z : Matrix (S → Loc) (S → Loc) ℂ) = diagonal f := by
    refine ⟨fun s => sgn (nocc (s z)), ?_⟩
    ext s s'; unfold Zz zl; rw [emb_entry]
    by_cases h : s = s'
    · subst h; simp
    · rw [diagonal_apply_ne _ h]; split_ifs with h2
      · rw [diagonal_apply_ne]; intro h3; apply h; funext y; by_cases hy : y = z
        · rw [hy]; exact h3
        · exact h2 y hy
      · rfl
  obtain ⟨f, hf⟩ := this
  rw [hf]; unfold JW; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
/-- sign of a site -/
def sz (x z : S) : ℂ := if x = z then -1 else 1
lemma sz_sq (x z : S) : sz x z * sz x z = 1 := by unfold sz; split_ifs <;> simp
lemma sz_re (x z : S) : star (sz x z) = sz x z := by unfold sz; split_ifs <;> simp
lemma c_gr (x z : S) (m : LMode) : Gr (Zz z) (sz x z) (cOp o x m) := by
  unfold FH.AR.Gr; show JW o x * emb x (cLoc m) * Zz z = _ • (Zz z * (JW o x * emb x (cLoc m)))
  unfold sz; split_ifs with h
  · subst h; rw [mul_assoc]; unfold Zz; rw [emb_mul, cl_z, emb_smul, mul_smul_comm, ← emb_mul]; congr 1
    rw [← mul_assoc, ← mul_assoc, show JW o x * emb x zl = emb x zl * JW o x from JW_Z x x]
  · rw [one_smul, mul_assoc]; unfold Zz; rw [emb_comm h, ← mul_assoc, ← mul_assoc, show JW o x * emb z zl = emb z zl * JW o x from JW_Z x z]
lemma hop_gr (x y z : S) (m k : LMode) : Gr (Zz z) (sz x z * sz y z) ((cOp o x m)ᴴ * cOp o y k) :=
  FH.AR.Gr.mul (gr_star (Zz_star z) (sz_sq _ _) (sz_re _ _) (c_gr x z m)) (c_gr y z k)
lemma ss (x y z : S) : (sz x z * sz y z) * (sz x z * sz y z) = 1 := by
  calc _ = (sz x z * sz x z) * (sz y z * sz y z) := by ring
    _ = 1 := by rw [sz_sq, sz_sq, one_mul]
lemma ssr (x y z : S) : star (sz x z * sz y z) = sz x z * sz y z := by rw [StarMul.star_mul, sz_re, sz_re, mul_comm]
lemma W_gr (r : ℝ) (x y z : S) : Gr (Zz z) (sz x z * sz y z) (Wop o r x y) := by
  unfold Wop
  refine FH.AR.Gr.neg (FH.AR.Gr.sum _ fun i _ => FH.AR.Gr.sum _ fun j _ => FH.AR.Gr.sum _ fun σ _ => FH.AR.Gr.smul _ (FH.AR.Gr.add (hop_gr _ _ _ _ _) ?_))
  exact gr_star (Zz_star z) (ss _ _ _) (ssr _ _ _) (hop_gr _ _ _ _ _)
lemma emb_gr {O : Matrix Loc Loc ℂ} (h : O * zl = zl * O) (x z : S) : Gr (Zz z) 1 (emb x O) := by
  rw [gr1]; unfold Zz
  by_cases e : x = z
  · subst e; rw [emb_mul, emb_mul, h]
  · exact emb_comm e _ _
lemma b_gr (x z : S) (m k : LMode) : Gr (Zz z) 1 ((cOp o x m)ᴴ * cOp o x k) := by have := hop_gr (o := o) x x z m k; rwa [sz_sq] at this
lemma hx_gr (x z : S) : Gr (Zz z) 1 (D.hx o x) := by
  have s1 : ∀ {A : Matrix (S → Loc) (S → Loc) ℂ}, Gr (Zz z) 1 A → Gr (Zz z) 1 Aᴴ := fun h => gr_star (Zz_star z) (one_mul 1) (star_one ℂ) h
  unfold Local.hx hRaw
  refine FH.AR.Gr.sub (FH.AR.Gr.sub (FH.AR.Gr.add (FH.AR.Gr.neg (FH.AR.Gr.sum _ fun j _ => FH.AR.Gr.sum _ fun σ _ => FH.AR.Gr.add (b_gr _ _ _ _) (s1 (b_gr _ _ _ _))))
    (FH.AR.Gr.smul _ (FH.AR.Gr.sum _ fun j _ => ?_))) (FH.AR.Gr.smul _ (FH.AR.Gr.one _))) (FH.AR.Gr.smul _ (emb_gr ?_ _ _))
  · have := FH.AR.Gr.mul (b_gr (o := o) x z (j,true) (j,true)) (b_gr (o := o) x z (j,false) (j,false)); rwa [one_mul] at this
  · unfold zl; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
lemma RX_gr (X : Finset S) (z : S) : Gr (Zz z) 1 (D.RX o X) := by
  rw [gr1]; unfold Local.RX
  have hk := kX_herm (D := D) (o := o) X
  exact fcal_comm hk _ (gr1.mp (FH.AR.Gr.sum _ fun x _ => hx_gr x z))
variable (hD : D.Good)
include hD
lemma pl_z : (kb D.v2 D.v2 + kb D.v4 D.v4) * zl = kb D.v2 D.v2 + kb D.v4 D.v4 ∧ zl * (kb D.v2 D.v2 + kb D.v4 D.v4) = kb D.v2 D.v2 + kb D.v4 D.v4 := by
  have e2 : ∀ s, (D.v2 s : ℂ) * sgn (nocc s) = D.v2 s := fun s => by
    by_cases h : D.v2 s = 0
    · rw [h]; simp
    · rw [nocc2 hD h]; simp [sgn]
  have e4 : ∀ s, (D.v4 s : ℂ) * sgn (nocc s) = D.v4 s := fun s => by
    by_cases h : D.v4 s = 0
    · rw [h]; simp
    · rw [nocc4 hD h]; norm_num [sgn]
  constructor
  · ext s t; unfold zl; rw [mul_diagonal]; show ((D.v2 s : ℂ) * D.v2 t + D.v4 s * D.v4 t) * _ = D.v2 s * D.v2 t + D.v4 s * D.v4 t
    linear_combination (D.v2 s : ℂ) * e2 t + (D.v4 s : ℂ) * e4 t
  · ext s t; unfold zl; rw [diagonal_mul]; show _ * ((D.v2 s : ℂ) * D.v2 t + D.v4 s * D.v4 t) = D.v2 s * D.v2 t + D.v4 s * D.v4 t
    linear_combination (D.v2 t : ℂ) * e2 s + (D.v4 t : ℂ) * e4 s
lemma PX_gr (X : Finset S) (z : S) : Gr (Zz z) 1 (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  induction X using Finset.induction_on with
  | empty => rw [PX_emp]; exact FH.AR.Gr.one _
  | insert x X hx ih =>
    rw [PX_ins hD hx]; have := FH.AR.Gr.mul (emb_gr ((pl_z hD).1.trans (pl_z hD).2.symm) x z) ih; rwa [one_mul] at this
lemma PX_Z {X : Finset S} {z : S} (hz : z ∈ X) : D.PX X * Zz z = (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) ∧ Zz z * D.PX X = (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  have a : Zz z * D.PX X = (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
    rw [← PX_mem hD hz, ← mul_assoc]; congr 1; unfold Zz Local.pS; rw [emb_mul, (pl_z hD).2]
  exact ⟨(gr1.mp (PX_gr hD X z)).trans a, a⟩
lemma SX_gr {X : Finset S} {A : Matrix (S → Loc) (S → Loc) ℂ} {s : ℂ} {z : S} (h : Gr (Zz z) s A) : Gr (Zz z) s (D.SX o X A) := by
  have a := FH.AR.Gr.mul (FH.AR.Gr.mul (RX_gr (D := D) (o := o) X z) h) (PX_gr hD X z)
  have b := FH.AR.Gr.mul (FH.AR.Gr.mul (PX_gr hD X z) h) (RX_gr (D := D) (o := o) X z)
  rw [one_mul, mul_one] at a b; exact FH.AR.Gr.sub a b
lemma offX_gr {X : Finset S} {A : Matrix (S → Loc) (S → Loc) ℂ} {s : ℂ} {z : S} (h : Gr (Zz z) s A) : Gr (Zz z) s (D.offX X A) := by
  have q : Gr (Zz z) 1 (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) := FH.AR.Gr.sub (FH.AR.Gr.one _) (PX_gr hD X z)
  have a := FH.AR.Gr.mul (FH.AR.Gr.mul (PX_gr hD X z) h) q
  have b := FH.AR.Gr.mul (FH.AR.Gr.mul q h) (PX_gr hD X z)
  rw [one_mul, mul_one] at a b; exact FH.AR.Gr.add a b
end S

section T
variable {L : ℕ} [NeZero L] {D : Local} (hD : D.Good)
lemma fs_ne (hL : 3 ≤ L) (e : Link L) : e.fst ≠ e.snd := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  intro h; unfold Link.fst Link.snd at h
  have : e1 L e.2 = 0 := by have := congrArg (fun t => t - e.1) h; simpa using this.symm
  cases h2 : e.2 <;> simp [e1, h2] at this
/-- different edges have different ends when `L ≥ 3` -/
lemma link_ext (hL : 3 ≤ L) {e e' : Link L} (h : e.set = e'.set) : e = e' := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have n2 : (1 : ZMod L) + 1 ≠ 0 := by
    intro h; have h3 : ((2:ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3; exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
  have a1 : e.fst ∈ e'.set := by rw [← h]; simp [Link.set]
  have a2 : e.snd ∈ e'.set := by rw [← h]; simp [Link.set]
  have ne := fs_ne hL e
  obtain ⟨x, j⟩ := e; obtain ⟨y, k⟩ := e'
  simp only [Link.set, Link.fst, Link.snd, Finset.mem_insert, Finset.mem_singleton] at a1 a2 ne
  rcases a1 with a1 | a1
  · subst a1
    rcases a2 with a2 | a2
    · exact absurd a2.symm ne
    · have := add_left_cancel a2; cases j <;> cases k <;> simp [e1] at this ⊢
  · exfalso
    rcases a2 with a2 | a2
    · have : e1 L k + e1 L j = 0 := by rw [a1, add_assoc] at a2; simpa using a2
      cases j <;> cases k <;> simp [e1] at this <;> exact n2 this
    · exact ne (a1.trans a2.symm)
include hD
lemma We_gr (e : Link L) (z : Site L) : Gr (Zz z) (sz e.fst z * sz e.snd z) (We D L e) := W_gr _ _ _ _
lemma PWP (hL : 3 ≤ L) (e : Link L) : D.PX e.set * We D L e * D.PX e.set = 0 := by
  have g := We_gr hD e e.fst
  have : sz e.fst e.fst * sz e.snd e.fst = -1 := by unfold sz; rw [if_pos rfl, if_neg (fs_ne hL e).symm]; ring
  rw [this] at g
  have m : e.fst ∈ e.set := by simp [Link.set]
  exact FH.AR.Gr.vanish g (PX_Z hD m).1 (PX_Z hD m).2
lemma sz_set (hL : 3 ≤ L) (e : Link L) (z : Site L) : sz e.fst z * sz e.snd z = if z ∈ e.set then -1 else 1 := by
  have := fs_ne hL e
  unfold sz Link.set; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : e.fst = z
  · subst h1; rw [if_pos rfl, if_neg (Ne.symm this), if_pos (Or.inl rfl)]; ring
  · by_cases h2 : e.snd = z
    · subst h2; rw [if_neg h1, if_pos rfl, if_pos (Or.inr rfl)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h); exacts [h1 h.symm, h2 h.symm])]; ring
/-- `P A₂(e,e') P = 0` for two different edges -/
lemma PA2P_ne (hL : 3 ≤ L) {e e' : Link L} (h : e ≠ e') : D.PX (e.set ∪ e'.set) * A2 D L e e' * D.PX (e.set ∪ e'.set) = 0 := by
  obtain ⟨z, hz, hs⟩ : ∃ z ∈ e.set ∪ e'.set, (sz e.fst z * sz e.snd z) * (sz e'.fst z * sz e'.snd z) = -1 := by
    by_contra hc; push_neg at hc
    apply h; apply link_ext hL; ext z
    by_cases h1 : z ∈ e.set <;> by_cases h2 : z ∈ e'.set
    · simp [h1, h2]
    · exact absurd (by rw [sz_set hD hL, sz_set hD hL, if_pos h1, if_neg h2]; ring) (hc z (Finset.mem_union_left _ h1))
    · exact absurd (by rw [sz_set hD hL, sz_set hD hL, if_neg h1, if_pos h2]; ring) (hc z (Finset.mem_union_right _ h2))
    · simp [h1, h2]
  have a : Gr (Zz z) (sz e.fst z * sz e.snd z) (S1e D L e) := SX_gr hD (We_gr hD e z)
  have b : Gr (Zz z) (sz e'.fst z * sz e'.snd z) (Be D L e') := FH.AR.Gr.sub (We_gr hD e' z) (FH.AR.Gr.smul _ (offX_gr hD (We_gr hD e' z)))
  have ab := FH.AR.Gr.mul a b; have ba := FH.AR.Gr.mul b a
  rw [mul_comm (sz e'.fst z * sz e'.snd z)] at ba
  have g := FH.AR.Gr.sub ab ba; rw [hs] at g
  exact FH.AR.Gr.vanish g (PX_Z hD hz).1 (PX_Z hD hz).2
/-- `φ_e` -/
def phiE (D : Local) (L : ℕ) [NeZero L] (e : Link L) : FOp L := (D.v0:ℂ) • 1 + (D.f:ℂ) • (nF e.fst + nF e.snd)
omit hD in
lemma P_pair (hD : D.Good) {x y : Site L} (h : x ≠ y) : (D.PX {x,y} : FOp L) = D.pS x * D.pS y := by
  rw [PX_ins hD (by simpa using h), ← insert_empty_eq y, PX_ins hD (by simp), PX_emp, mul_one]
lemma nF_p (x : Site L) : (nF x : FOp L) * D.pS x = (D.bF x)ᴴ * D.bF x ∧ D.pS x * (nF x : FOp L) = (D.bF x)ᴴ * D.bF x := by
  have d := n_diff hD (L := L) x
  have e : (nF x : FOp L) = (D.bF x)ᴴ * D.bF x + D.qF x * nF x * D.qF x := by rw [← d]; abel
  have qp : D.qF x * D.pS x = (0 : FOp L) := by unfold Local.qF; rw [sub_mul, pS_sq hD, one_mul, sub_self]
  have pq : D.pS x * D.qF x = (0 : FOp L) := by unfold Local.qF; rw [mul_sub, pS_sq hD, mul_one, sub_self]
  have bp : D.bF x * D.pS x = (D.bF x : FOp L) := b_p hD x
  have pb : D.pS x * (D.bF x)ᴴ = (D.bF x : FOp L)ᴴ := by have := congrArg conjTranspose bp; rwa [conjTranspose_mul, pS_star] at this
  constructor
  · rw [e, add_mul, mul_assoc _ (D.bF x), bp, mul_assoc _ (D.qF x), qp, mul_zero, add_zero]
  · rw [e, mul_add, ← mul_assoc, pb, mul_assoc (D.qF x), ← mul_assoc (D.pS x), pq, zero_mul, add_zero]
/-- `(n_x + n_y)` on the successful space of the edge -/
lemma nF_P (hL : 3 ≤ L) (e : Link L) : (nF e.fst + nF e.snd) * D.PX e.set = ((D.bF e.fst)ᴴ * D.bF e.fst + (D.bF e.snd)ᴴ * D.bF e.snd) * D.PX e.set ∧
    D.PX e.set * (nF e.fst + nF e.snd) = (nF e.fst + nF e.snd) * (D.PX e.set : FOp L) := by
  have ne := fs_ne hL e
  unfold Link.set; rw [P_pair hD ne]
  generalize e.fst = x at *; generalize e.snd = y at *
  have bbp : ∀ x : Site L, (D.bF x)ᴴ * D.bF x * D.pS x = ((D.bF x)ᴴ * D.bF x : FOp L) := fun x => by rw [mul_assoc, b_p hD]
  have cpp : (D.pS x : FOp L) * D.pS y = D.pS y * D.pS x := emb_comm ne _ _
  have c1 : (nF y : FOp L) * D.pS x = D.pS x * nF y := by rw [nF_emb (TT_im (0 : Site L))]; exact emb_comm ne.symm _ _
  have c2 : (nF x : FOp L) * D.pS y = D.pS y * nF x := by rw [nF_emb (TT_im (0 : Site L))]; exact emb_comm ne _ _
  obtain ⟨a1, a2⟩ := nF_p hD (L := L) x; obtain ⟨b1, b2⟩ := nF_p hD (L := L) y
  exact alg_n a1 a2 b1 b2 (bbp x) (bbp y) cpp c1 c2
/-- the diagonal part for `e = e'` -/
lemma PA2P_eq (hL : 3 ≤ L) (e : Link L) : D.PX (e.set ∪ e.set) * A2 D L e e * D.PX (e.set ∪ e.set) =
    phiE D L e - D.QX e.set * phiE D L e * D.QX e.set + (D.Js:ℂ) • ((D.bF e.fst)ᴴ * D.bF e.snd + (D.bF e.snd)ᴴ * D.bF e.fst) := by
  obtain ⟨-, -, r1, r2⟩ := RX_alg hD (o := oT L) e.set
  rw [Finset.union_self]
  have a : D.PX e.set * A2 D L e e * D.PX e.set = -(D.PX e.set * We D L e * D.RX (oT L) e.set * We D L e * D.PX e.set) := FH.A.A_4_item1_same (PX_sq hD _) r1 r2 (PWP hD hL e)
  have b : D.PX e.set * We D L e * D.RX (oT L) e.set * We D L e * D.PX e.set = -((D.v0:ℂ) • D.PX e.set + (D.f:ℂ) • (((D.bF e.fst)ᴴ * D.bF e.fst + (D.bF e.snd)ᴴ * D.bF e.snd) * D.PX e.set) + (D.Js:ℂ) • ((D.bF e.fst)ᴴ * D.bF e.snd + (D.bF e.snd)ᴴ * D.bF e.fst)) := by
    refine Eq.trans ?_ (edge_PWRWP hD (by omega) (fs_ne hL e)); simp only [mul_assoc]; rfl
  obtain ⟨n1, n2⟩ := nF_P hD hL e
  have cm : D.PX e.set * phiE D L e = phiE D L e * D.PX e.set := by
    unfold phiE; rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, n2]
  have pp : D.PX e.set * D.PX e.set = (D.PX e.set : FOp L) := PX_sq hD _
  have q : D.QX e.set * phiE D L e * D.QX e.set = phiE D L e - phiE D L e * D.PX e.set := by
    unfold Local.QX; rw [sub_mul, sub_mul, one_mul, cm, mul_sub, mul_one, mul_assoc, mul_sub, mul_one, pp]; simp
  have e3 : phiE D L e * D.PX e.set = (D.v0:ℂ) • D.PX e.set + (D.f:ℂ) • (((D.bF e.fst)ᴴ * D.bF e.fst + (D.bF e.snd)ᴴ * D.bF e.snd) * D.PX e.set) := by
    unfold phiE; rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, n1]
  rw [a, b, q, e3]; abel
#print axioms PA2P_eq
end T
end FH.HX
