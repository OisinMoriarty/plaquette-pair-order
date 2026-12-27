/-
FH.R6_Re: **the entries of the letters in the site basis are real** (`let_re`; A.4, A.5(5)): every letter is real in the occupation basis, invariant under the exchange of the layers, and even in each layer; the basis vectors that are odd under the exchange carry the factor `i`. So `f_Z` is real at real fields (`f0_re`). No axioms, no `sorry`.
-/
import FH.R6_Let
import FH.PD_Real
import FH.PB_F0
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm FH.PD
open scoped Kronecker
set_option linter.all false
noncomputable section
namespace FH.R6
section alg
variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}
/-- number of electrons -/
def cn (s : S → Loc) : ℕ := ∑ x, pL (s x)
/-- parity is kept -/
def E1 (A : Matrix (S → Loc) (S → Loc) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → (-1 : ℂ) ^ cn s = (-1) ^ cn s'
lemma E1.cons {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Cons A) : E1 A := fun s s' hs => by
  have a := h.entry hs
  have e : ∀ s : S → Loc, cn s = (cc2 s).1 + (cc2 s).2 := fun s => by
    unfold cn cc2 HI.cnt pL; simp only; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => nocc_split _
  rw [e, e, a]
lemma E1.b (hD : D.Good) (x : S) : E1 (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := fun s s' h => by
  unfold Local.bF at h; rw [emb_entry] at h
  split_ifs at h with hy
  · have h4 : D.v4 (s' x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have h2 : D.v2 (s x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have a := nocc4 hD h4; have c := nocc2 hD h2
    have hq : cn s + 2 = cn s' := by
      unfold cn
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => pL (s' y)) (Finset.mem_univ x)]
      rw [Finset.sum_congr rfl fun y hy' => by rw [hy y (Finset.ne_of_mem_erase hy')]]; unfold pL; rw [a, c]; ring
    rw [← hq, pow_add]; norm_num
  · exact absurd rfl h
lemma E1.star {A : Matrix (S → Loc) (S → Loc) ℂ} (h : E1 A) : E1 Aᴴ := fun s s' hs => (h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero])).symm
abbrev MM2 (S : Type) := Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ
/-- exchange of the layers -/
def sw (A : MM2 S) : MM2 S := fun p q => A p.swap q.swap
lemma sw_mul (A B : MM2 S) : sw (A * B) = sw A * sw B := by
  ext p q; show ∑ r, A p.swap r * B r q.swap = ∑ r : (S → Loc) × (S → Loc), A p.swap r.swap * B r.swap q.swap
  exact (Equiv.sum_comp (Equiv.prodComm _ _) fun r => A p.swap r * B r q.swap).symm
lemma sw_l1 (A : Matrix (S → Loc) (S → Loc) ℂ) : sw (l1 A) = l2 A := by
  ext p q; show A p.2 q.2 * (1 : Matrix (S → Loc) (S → Loc) ℂ) p.1 q.1 = (1 : Matrix (S → Loc) (S → Loc) ℂ) p.1 q.1 * A p.2 q.2; ring
lemma sw_l2 (A : Matrix (S → Loc) (S → Loc) ℂ) : sw (l2 A) = l1 A := by
  ext p q; show (1 : Matrix (S → Loc) (S → Loc) ℂ) p.2 q.2 * A p.1 q.1 = A p.1 q.1 * (1 : Matrix (S → Loc) (S → Loc) ℂ) p.2 q.2; ring
/-- even in each layer -/
def E2 (A : MM2 S) : Prop := ∀ p q, A p q ≠ 0 → (-1 : ℂ) ^ cn p.1 = (-1) ^ cn q.1 ∧ (-1 : ℂ) ^ cn p.2 = (-1) ^ cn q.2
/-- real, symmetric, even -/
structure RS (A : MM2 S) : Prop where
  re : Rl A
  sw : sw A = A
  ev : E2 A
variable {A B : MM2 S}
lemma E2.mul (h : E2 A) (h' : E2 B) : E2 (A * B) := fun s s' hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have a := h _ _ (left_ne_zero_of_mul ht); have b := h' _ _ (right_ne_zero_of_mul ht); exact ⟨a.1.trans b.1, a.2.trans b.2⟩
lemma E2.add (h : E2 A) (h' : E2 B) : E2 (A + B) := fun s s' hs => by
  by_cases e : A s s' = 0
  · exact h' s s' fun e' => hs (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h s s' e
lemma E2.smul (c : ℂ) (h : E2 A) : E2 (c • A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.smul_apply, e, smul_zero])
lemma E2.neg (h : E2 A) : E2 (-A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.neg_apply, e, neg_zero])
lemma E2.star (h : E2 A) : E2 Aᴴ := fun s s' hs => by
  have a := h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero]); exact ⟨a.1.symm, a.2.symm⟩
lemma E1.l1 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : E1 A) : E2 (l1 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l1 A) s s' = A s.1 s'.1 * (1 : Matrix (S → Loc) (S → Loc) ℂ) s.2 s'.2 := rfl
  rw [e] at hs
  have b : s.2 = s'.2 := by by_contra h; exact right_ne_zero_of_mul hs (one_apply_ne h)
  exact ⟨h _ _ (left_ne_zero_of_mul hs), by rw [b]⟩
lemma E1.l2 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : E1 A) : E2 (l2 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l2 A) s s' = (1 : Matrix (S → Loc) (S → Loc) ℂ) s.1 s'.1 * A s.2 s'.2 := rfl
  rw [e] at hs
  have b : s.1 = s'.1 := by by_contra h; exact left_ne_zero_of_mul hs (one_apply_ne h)
  exact ⟨by rw [b], h _ _ (right_ne_zero_of_mul hs)⟩
lemma RS.mul (h : RS A) (h' : RS B) : RS (A * B) := ⟨.mul h.re h'.re, by rw [sw_mul, h.sw, h'.sw], h.ev.mul h'.ev⟩
lemma RS.add (h : RS A) (h' : RS B) : RS (A + B) := ⟨.add h.re h'.re, by show FH.R6.sw A + FH.R6.sw B = _; rw [h.sw, h'.sw], h.ev.add h'.ev⟩
lemma RS.neg (h : RS A) : RS (-A) := ⟨.neg h.re, by show -FH.R6.sw A = _; rw [h.sw], h.ev.neg⟩
lemma RS.sub (h : RS A) (h' : RS B) : RS (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma RS.smul (c : ℂ) (hc : (starRingEnd ℂ) c = c) (h : RS A) : RS (c • A) := ⟨fun i j => by rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, h.re], by show c • FH.R6.sw A = _; rw [h.sw], h.ev.smul c⟩
lemma RS.star (h : RS A) : RS Aᴴ := ⟨.star h.re, by ext p q; show Star.star (FH.R6.sw A q p) = Star.star (A q p); rw [h.sw], h.ev.star⟩
lemma RS.zero : RS (0 : MM2 S) := ⟨Rz, rfl, fun _ _ h => absurd rfl h⟩
lemma RS.one : RS (1 : MM2 S) := ⟨.one, by ext p q; show (1 : MM2 S) p.swap q.swap = (1 : MM2 S) p q; simp only [one_apply, Prod.swap_inj], fun p q h => by
  have : p = q := by by_contra k; exact h (one_apply_ne k)
  rw [this]; exact ⟨rfl, rfl⟩⟩
lemma RS.two {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Rl A) (h' : E1 A) : RS (two A) := ⟨.add (Rl1 h) (Rl2 h), by show FH.R6.sw (l1 A) + FH.R6.sw (l2 A) = l1 A + l2 A; rw [sw_l1, sw_l2, add_comm], h'.l1.add h'.l2⟩
/-- a product over the two layers -/
lemma RS.pair {A B : Matrix (S → Loc) (S → Loc) ℂ} (h : Rl A) (k : Rl B) (h' : E1 A) (k' : E1 B) : RS (l1 A * l2 B + l2 A * l1 B) :=
  ⟨.add (.mul (Rl1 h) (Rl2 k)) (.mul (Rl2 h) (Rl1 k)), by show FH.R6.sw (l1 A * l2 B) + FH.R6.sw (l2 A * l1 B) = _; rw [sw_mul, sw_mul, sw_l1, sw_l2, sw_l1, sw_l2, add_comm], (h'.l1.mul k'.l2).add (h'.l2.mul k'.l1)⟩
end alg
section mats
lemma c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
variable {D : Local} (hD : D.Good) {s : FHG.Shape}
local notation "σ" => fun c : ℂ => (starRingEnd ℂ) c = c
/-- one layer: real and conserving -/
structure RC1 (A : M1 s) : Prop where
  re : Rl A
  c : Cons A
lemma RC1.mul {A B : M1 s} (h : RC1 A) (h' : RC1 B) : RC1 (A * B) := ⟨h.re.mul h'.re, h.c.mul h'.c⟩
lemma RC1.sub {A B : M1 s} (h : RC1 A) (h' : RC1 B) : RC1 (A - B) := ⟨h.re.sub h'.re, h.c.sub h'.c⟩
lemma RC1.smul {A : M1 s} (c : ℂ) (hc : σ c) (h : RC1 A) : RC1 (c • A) := ⟨fun i j => by rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, h.re], h.c.smul c⟩
lemma RC1.zero : RC1 (0 : M1 s) := ⟨Rz, Cons.zero⟩
lemma RC1.two {A : M1 s} (h : RC1 A) : RS (two A) := RS.two h.re (.cons h.c)
lemma Wh_r (a : At s) : RC1 (Wh D s a) := by
  refine ⟨?_, Wh_c a⟩
  unfold Wh
  refine .neg (.sum _ fun i => .sum _ fun j => Rl.smul ?_ _)
  dsimp only; split_ifs
  · exact (RcO _ _ _).star.mul (RcO _ _ _)
  · exact ((RcO _ _ _).star.mul (RcO _ _ _)).star
include hD
lemma SX_r (X : Finset s.V) {A : M1 s} (h : RC1 A) : RC1 (D.SX (ord s) X A) := ⟨RSX _ X h.re, SX_cons hD _ _ h.c⟩
lemma of_r (X : Finset s.V) {A : M1 s} (h : RC1 A) : RC1 (D.offX X A) := ⟨Rof X h.re, offX_cons hD _ h.c⟩
lemma QX_r (X : Finset s.V) : RC1 (D.QX X : M1 s) := ⟨RQX X, QX_cons hD X⟩
lemma PX_r (X : Finset s.V) : RC1 (D.PX X : M1 s) := ⟨RPX X, PX_cons hD X⟩
lemma br_r {A B : As s} (h : RC1 A.2) (h' : RC1 B.2) : RC1 (FH.PA.br s A B).2 := by
  unfold FH.PA.br; dsimp only; split_ifs
  · exact .zero
  · exact (h.mul h').sub (h'.mul h)
lemma SA_r (a : At s) : RC1 (SA D s a) := SX_r hD _ (Wh_r a)
lemma A2_r (a a' : At s) : RC1 (A2h D s a a').2 := br_r hD (SA_r hD a) ((Wh_r a').sub ((of_r hD _ (Wh_r a')).smul _ (by simp [c2])))
lemma S2_r (p : At s × At s) : RC1 (S2h D s p).2 := SX_r hD _ (A2_r hD _ _)
lemma nst_r (l1 : List (At s)) (l2 : List (At s × At s)) (A : As s) (h : RC1 A.2) : RC1 (nst D s A l1 l2).2 := by
  have a : ∀ (l : List (At s)) (A : As s), RC1 A.2 → RC1 (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).2 := fun l => by
    induction l with
    | nil => exact fun A h => h
    | cons x l ih => exact fun A h => ih _ (br_r hD (A := (XA s x, SA D s x)) (SA_r hD x) h)
  have b : ∀ (l : List (At s × At s)) (A : As s), RC1 A.2 → RC1 (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A).2 := fun l => by
    induction l with
    | nil => exact fun A h => h
    | cons x l ih => exact fun A h => ih _ (br_r hD (S2_r hD x) h)
  exact b l2 _ (a l1 _ h)
lemma PP_r (X : Finset s.V) : RS (PP D s X) := by
  have p := PX_r hD X
  refine ⟨.mul (Rl1 p.re) (Rl2 p.re), ?_, (E1.cons p.c).l1.mul (E1.cons p.c).l2⟩
  unfold PP; rw [sw_mul, sw_l1, sw_l2]
  ext a b
  rw [mul_apply, mul_apply]
  have e : ∀ A B : M1 s, l1 A * l2 B = l2 B * l1 A := fun A B => by unfold l1 l2; rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  rw [← mul_apply, ← mul_apply, e]
lemma QQ_r (X : Finset s.V) : RS (QQ' D s X) := RS.one.sub (PP_r hD X)
lemma C_r (x y : s.V) : RS (Cxy D x y) := by
  have := RS.pair (RbF (D := D) x).star (RbF (D := D) y) (E1.b hD x).star (E1.b hD y)
  have e : Cxy D x y = l1 (D.bF x)ᴴ * l2 (D.bF y) + l2 (D.bF x)ᴴ * l1 (D.bF y) := by
    unfold Cxy l1 l2; rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
  rw [e]; exact this
theorem mat_r (ε : ℝ) (hor : Bool) (l : Lt s) : RS (l.mat D ε hor) := by
  have q := fun X => QX_r (s := s) hD X
  rcases l with a | p | e | p | p | p | p | p
  · exact (((q _).mul (Wh_r a)).mul (q _)).two.smul _ (by simp [c2])
  · exact (((q _).mul (A2_r hD _ _)).mul (q _)).two.smul _ (by simp [c2])
  · have z : ∀ x : s.V, RC1 (qq x : M1 s) := fun x => ⟨Rqq x, by
      refine Cons.of_entry fun a b h => ?_
      have : a = b := by
        by_contra hc; apply h; unfold qq; rw [emb_entry]
        split_ifs with k
        · refine diagonal_apply_ne _ fun e => hc (funext fun y => ?_)
          by_cases y0 : y = x
          · rw [y0, e]
          · exact k y y0
        · rfl
      rw [this]⟩
    refine (((q _).mul ⟨.add (.smul .one _) (.smul (.add (z _).re (z _).re) _), (Cons.one.smul _).add (((z _).c.add (z _).c).smul _)⟩).mul (q _)).two.smul _ (by simp [c2])
  · have h0 : Rl ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) ∧ E1 ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) := ⟨(RbF _).star.mul (RbF _), fun a b h => by
      rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ((E1.b hD _).star _ _ (left_ne_zero_of_mul ht)).trans (E1.b hD _ _ _ (right_ne_zero_of_mul ht))⟩
    have h1 : ∀ A : M1 s, Rl A ∧ E1 A → RS (l1 A * (1 - l2 (D.PX (Xe s p.1))) + l2 A * (1 - l1 (D.PX (Xe s p.1)))) := fun A h => by
      have r := RS.pair h.1 (PX_r (s := s) hD (Xe s p.1)).re h.2 (.cons (PX_r hD (Xe s p.1)).c)
      have : l1 A * (1 - l2 (D.PX (Xe s p.1))) + l2 A * (1 - l1 (D.PX (Xe s p.1))) = two A - (l1 A * l2 (D.PX (Xe s p.1)) + l2 A * l1 (D.PX (Xe s p.1))) := by
        unfold two; rw [mul_sub, mul_sub, mul_one, mul_one]; abel
      rw [this]; exact (RS.two h.1 h.2).sub r
    show RS ((1/2:ℂ) • (l1 (if p.2 then _ else _) * _ + l2 (if p.2 then _ else _) * _))
    refine RS.smul _ (by simp [c2]) ?_
    split_ifs; exacts [h1 _ h0, h1 _ ⟨h0.1.star, h0.2.star⟩]
  · show RS (if p.1.1.2 = hor then _ else _)
    split_ifs
    · exact ((QQ_r hD _).mul (C_r hD _ _)).mul (QQ_r hD _)
    · exact ((QQ_r hD _).mul (C_r hD _ _).star.neg).mul (QQ_r hD _)
    · exact .zero
  · refine ((QQ_r hD _).mul ?_).mul (QQ_r hD _)
    show RS (two _)
    split_ifs
    · exact .two (RbF _).star (E1.b hD _).star
    · exact .two (RbF _) (E1.b hD _)
  · show RS (if _ then _ else _)
    split_ifs
    · refine (RC1.two ?_).smul _ (by simp [c2])
      exact (nst_r hD _ _ _ ((Wh_r _).sub ((of_r hD _ (Wh_r _)).smul _ (by simp [c2])))).smul _ (by simp [c2])
    · exact .zero
  · show RS (if _ then _ else _)
    split_ifs
    · exact .zero
    · refine (RC1.two ?_).smul _ (by simp [c2])
      exact (nst_r hD _ _ _ (of_r hD _ (A2_r hD _ _))).smul _ (by simp [c2])
omit hD
/-! ## the site basis -/
variable (b : SBas D)
def wv (α : s.V → b.Λ) (p : (s.V → Loc) × (s.V → Loc)) : ℂ := ∏ x, b.u (α x) (p.1 x, p.2 x)
def sg' (α : s.V → b.Λ) : ℂ := ∏ x, if b.od (α x) then (-1 : ℂ) else 1
lemma sg_sq (α : s.V → b.Λ) : sg' b α * sg' b α = 1 := by
  unfold sg'; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun x _ => by split_ifs <;> norm_num
lemma wv_star (α : s.V → b.Λ) (p) : star (wv b α p) = sg' b α * wv b α p := by
  unfold wv sg'; rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have r := b.real (α x) (p.1 x, p.2 x)
  split_ifs at r ⊢ with h
  · rw [Complex.star_def]; apply Complex.ext <;> simp [r]
  · rw [Complex.star_def]; apply Complex.ext <;> simp [r]
lemma wv_swap (α : s.V → b.Λ) (p) : PA.Ks s p.swap * wv b α p.swap = (-1 : ℂ) ^ (cn p.1 * cn p.2) * (sg' b α * (PA.Ks s p * wv b α p)) := by
  have h1 : (∏ x, (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 x))) * wv b α p.swap = sg' b α * wv b α p := by
    unfold wv sg'; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => b.hod (α x) (p.1 x, p.2 x)
  have h2 : (∏ x, (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 x))) * (∏ x, (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 x))) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun x _ => by rw [← mul_pow]; norm_num
  have h3 : PA.Ks s p.swap * PA.Ks s p * (∏ x, (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 x))) = (-1 : ℂ) ^ (cn p.1 * cn p.2) := by
    have e : PA.Ks s p.swap = ∏ x : s.V, ∏ y : s.V, if ord s x < ord s y then (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 y)) else 1 := by
      unfold PA.Ks; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
      show (if ord s x < ord s y then (-1 : ℂ) ^ (pL (p.2 y) * pL (p.1 x)) else 1) = _
      rw [mul_comm (pL (p.2 y))]
    rw [e]; unfold PA.Ks cn
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.mul_prod_erase _ (fun y => (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 y))) (Finset.mem_univ x), ← Finset.mul_prod_erase _ (fun y => (if ord s x < ord s y then _ else _) * _) (Finset.mem_univ x)]
    rw [if_neg (lt_irrefl _), one_mul, one_mul, mul_comm]; congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have ne : ord s x ≠ ord s y := fun e => (Finset.ne_of_mem_erase hy) (ord_inj s e).symm
    rcases lt_or_gt_of_ne ne with l | l
    · rw [if_pos l, if_neg (lt_asymm l), mul_one]
    · rw [if_neg (lt_asymm l), if_pos l, one_mul]
  have k := Ks_sq s p
  generalize (∏ x, (-1 : ℂ) ^ (pL (p.1 x) * pL (p.2 x))) = t at *
  calc PA.Ks s p.swap * wv b α p.swap = (PA.Ks s p.swap * PA.Ks s p * t) * (PA.Ks s p * (t * wv b α p.swap)) := by linear_combination (-(PA.Ks s p.swap * wv b α p.swap) * (PA.Ks s p * PA.Ks s p)) * h2 - (PA.Ks s p.swap * wv b α p.swap) * k
    _ = _ := by rw [h3, h1]; ring
lemma sit_ap (A : M2 s) (β α : s.V → b.Λ) : sit b s A β α = ∑ q, ∑ p, star (PA.Ks s p * wv b β p) * A p q * (PA.Ks s q * wv b α q) := by
  unfold sit; rw [mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_apply]; unfold Um; rw [star_star]; rfl
theorem sit_re {A : M2 s} (h : RS A) (β α : s.V → b.Λ) : star (sit b s A β α) = sit b s A β α := by
  have c : star (sit b s A β α) = sg' b β * sg' b α * sit b s A β α := by
    rw [sit_ap, star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    have r : star (A p q) = A p q := h.re p q
    rw [star_mul', star_mul', star_star, r, star_mul', star_mul', Ks_star, Ks_star, wv_star, wv_star]
    linear_combination (-(PA.Ks s p * wv b β p * A p q * PA.Ks s q * wv b α q * sg' b α)) * sg_sq b β
  have w : sit b s A β α = sg' b β * sg' b α * sit b s A β α := by
    conv_lhs => rw [sit_ap, ← Equiv.sum_comp (Equiv.prodComm _ _)]
    rw [sit_ap, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Equiv.sum_comp (Equiv.prodComm _ _), Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    show star (PA.Ks s p.swap * wv b β p.swap) * A p.swap q.swap * (PA.Ks s q.swap * wv b α q.swap) = _
    have e : A p.swap q.swap = A p q := congrFun (congrFun h.sw p) q
    rw [e, wv_swap, wv_swap]
    by_cases z : A p q = 0
    · rw [z]; ring
    · obtain ⟨e1, e2⟩ := h.ev p q z
      have s1 : (-1 : ℂ) ^ (cn p.1 * cn p.2) = (-1) ^ (cn q.1 * cn q.2) := by rw [pow_mul, e1, ← pow_mul, mul_comm, pow_mul, e2, ← pow_mul, mul_comm]
      have s2 : ((-1 : ℂ) ^ (cn q.1 * cn q.2)) * (-1) ^ (cn q.1 * cn q.2) = 1 := by rw [← mul_pow]; norm_num
      have s3 : star ((-1 : ℂ) ^ (cn q.1 * cn q.2)) = (-1) ^ (cn q.1 * cn q.2) := by rw [star_pow, star_neg, star_one]
      have s4 : star (sg' b β) = sg' b β := by unfold sg'; rw [star_prod]; exact Finset.prod_congr rfl fun x _ => by split_ifs <;> simp
      rw [s1, star_mul', star_mul', s3, s4]
      linear_combination (sg' b β * star (PA.Ks s p * wv b β p) * A p q * (sg' b α * (PA.Ks s q * wv b α q))) * s2
  rw [c, ← w]
end mats
/-- **`f_Z` is real at real fields** -/
theorem f0_re {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) (Z) (ω : Hs d) (θ) (y : Fin 4 → ℝ) : (f0 b ε P hor d J κ Z ω θ fun i => (y i : ℂ)).im = 0 := by
  have k : ∀ z : ℂ, (starRingEnd ℂ) z = z → z.im = 0 := fun z h => Complex.conj_eq_iff_im.1 h
  apply k
  have a : (starRingEnd ℂ) (swF b ε P hor d J (fun i => (y i : ℂ)) θ) = swF b ε P hor d J (fun i => (y i : ℂ)) θ := by
    unfold swF
    rw [map_mul, map_prod]; congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      have c1 : ∀ z : ZMod 2, (starRingEnd ℂ) (AR.sg z) = AR.sg z := fun z => by unfold AR.sg; split_ifs <;> simp
      have c2 := sit_re b (mat_r hD ε hor (θ.1.2.1 k).1) (θ.1.2.1 k).2.2 (θ.1.2.1 k).2.1
      have c3 : (starRingEnd ℂ) (Lt.fy (fun i => (y i : ℂ)) (θ.1.2.1 k).1) = Lt.fy (fun i => (y i : ℂ)) (θ.1.2.1 k).1 := by
        unfold Lt.fy; rw [map_mul, ← Complex.exp_conj]; congr 1
        · congr 1; simp
        · split_ifs <;> simp
      rw [map_mul, map_mul, map_mul, c1, c3, Complex.conj_ofReal]
      congr 2
    · rw [← Complex.exp_conj]; congr 1; simp
  unfold f0
  rw [map_mul, map_mul, map_mul, map_div₀, a, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1; split_ifs <;> simp
end FH.R6
#print axioms FH.R6.f0_re
