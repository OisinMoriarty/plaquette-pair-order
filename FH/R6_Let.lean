/-
FH.R6_Let: **every letter of Lemma A.5 changes the doubled up count by its source** (`let_up`): exchange, hops and nested commutators conserve it, a pin letter changes it by one. Used for the balance of the mark lists (B.D3). No axioms, no `sorry`.
-/
import FH.PC_A5a
import FH.HR_Cons
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm
open scoped Kronecker
set_option linter.all false
noncomputable section
namespace FH.R6
section one
variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}
/-- `A` changes the up count by `k` -/
def U1p (k : ℤ) (A : Matrix (S → Loc) (S → Loc) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → (cnt nup s : ℤ) = cnt nup s' + k
lemma U1p.of_cons {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Cons A) : U1p 0 A := fun s s' hs => by
  have := congrArg Prod.fst (h.entry hs); unfold cc2 at this; simp only at this; rw [this]; ring
lemma U1p.star {k : ℤ} {A : Matrix (S → Loc) (S → Loc) ℂ} (h : U1p k A) : U1p (-k) Aᴴ := fun s s' hs => by
  have := h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero]); omega
lemma b_up (hD : D.Good) (x : S) : U1p (-1) (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := fun s s' h => by
  unfold Local.bF at h; rw [emb_entry] at h
  split_ifs at h with hy
  · have h4 : D.v4 (s' x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have h2 : D.v2 (s x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have a := hD.four _ h4; have c := hD.two _ h2
    have hq : cnt nup s + nup (s' x) = cnt nup s' + nup (s x) := by
      unfold HI.cnt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => nup (s' y)) (Finset.mem_univ x)]
      rw [Finset.sum_congr rfl fun y hy' => by rw [hy y (Finset.ne_of_mem_erase hy')]]; ring
    rw [a.1, c.1] at hq; omega
  · exact absurd rfl h
lemma U1p.mul {k l : ℤ} {A B : Matrix (S → Loc) (S → Loc) ℂ} (h : U1p k A) (h' : U1p l B) : U1p (k + l) (A * B) := fun s s' hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have := h _ _ (left_ne_zero_of_mul ht); have := h' _ _ (right_ne_zero_of_mul ht); omega
/-- on two layers -/
def U2p (k : ℤ) (A : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → (cnt nup s.1 + cnt nup s.2 : ℤ) = cnt nup s'.1 + cnt nup s'.2 + k
variable {A B : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ} {k l : ℤ}
lemma U2p.mul (h : U2p k A) (h' : U2p l B) : U2p (k + l) (A * B) := fun s s' hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have := h _ _ (left_ne_zero_of_mul ht); have := h' _ _ (right_ne_zero_of_mul ht); omega
lemma U2p.add (h : U2p k A) (h' : U2p k B) : U2p k (A + B) := fun s s' hs => by
  by_cases e : A s s' = 0
  · exact h' s s' fun e' => hs (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h s s' e
lemma U2p.smul (c : ℂ) (h : U2p k A) : U2p k (c • A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.smul_apply, e, smul_zero])
lemma U2p.neg (h : U2p k A) : U2p k (-A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.neg_apply, e, neg_zero])
lemma U2p.sub (h : U2p k A) (h' : U2p k B) : U2p k (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma U2p.star (h : U2p k A) : U2p (-k) Aᴴ := fun s s' hs => by
  have := h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero]); omega
lemma U2p.one : U2p 0 (1 : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) := fun s s' hs => by
  have : s = s' := by by_contra h; exact hs (one_apply_ne h)
  rw [this]; ring
lemma U2p.zero : U2p k (0 : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) := fun s s' hs => absurd rfl hs
lemma U1p.l1 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : U1p k A) : U2p k (l1 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l1 A) s s' = A s.1 s'.1 * (1 : Matrix (S → Loc) (S → Loc) ℂ) s.2 s'.2 := rfl
  rw [e] at hs
  have a := h _ _ (left_ne_zero_of_mul hs)
  have b : s.2 = s'.2 := by by_contra h; exact right_ne_zero_of_mul hs (one_apply_ne h)
  rw [b, a]; ring
lemma U1p.l2 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : U1p k A) : U2p k (l2 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l2 A) s s' = (1 : Matrix (S → Loc) (S → Loc) ℂ) s.1 s'.1 * A s.2 s'.2 := rfl
  rw [e] at hs
  have a := h _ _ (right_ne_zero_of_mul hs)
  have b : s.1 = s'.1 := by by_contra h; exact left_ne_zero_of_mul hs (one_apply_ne h)
  rw [b, a]; ring
lemma U1p.two {A : Matrix (S → Loc) (S → Loc) ℂ} (h : U1p k A) : U2p k (two A) := h.l1.add h.l2
end one
section letters
variable {D : Local} (hD : D.Good) {s : FHG.Shape}
lemma Wh_c (a : At s) : Cons (Wh D s a) := by
  unfold Wh
  refine Cons.neg (Cons.sum _ fun i => Cons.sum _ fun j => Cons.smul _ ?_)
  dsimp only; split_ifs
  · exact hop_cons ..
  · exact (hop_cons ..).star
include hD
lemma br_c {A B : As s} (h : Cons A.2) (h' : Cons B.2) : Cons (FH.PA.br s A B).2 := by
  unfold FH.PA.br; dsimp only; split_ifs
  · exact Cons.zero
  · exact (h.mul h').sub (h'.mul h)
lemma SA_c (a : At s) : Cons (SA D s a) := SX_cons hD _ _ (Wh_c a)
lemma A2_c (a a' : At s) : Cons (A2h D s a a').2 := br_c hD (SA_c hD a) ((Wh_c a').sub ((offX_cons hD _ (Wh_c a')).smul _))
lemma S2_c (p : At s × At s) : Cons (S2h D s p).2 := SX_cons hD _ _ (A2_c hD _ _)
lemma nst_c (l1 : List (At s)) (l2 : List (At s × At s)) (A : As s) (h : Cons A.2) : Cons (nst D s A l1 l2).2 := by
  have a : ∀ (l : List (At s)) (A : As s), Cons A.2 → Cons (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).2 := fun l => by
    induction l with
    | nil => exact fun A h => h
    | cons x l ih => exact fun A h => ih _ (br_c hD (A := (XA s x, SA D s x)) (SA_c hD x) h)
  have b : ∀ (l : List (At s × At s)) (A : As s), Cons A.2 → Cons (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A).2 := fun l => by
    induction l with
    | nil => exact fun A h => h
    | cons x l ih => exact fun A h => ih _ (br_c hD (S2_c hD x) h)
  exact b l2 _ (a l1 _ h)
lemma PP_u (X : Finset s.V) : U2p 0 (PP D s X) := (U1p.of_cons (PX_cons hD X)).l1.mul (U1p.of_cons (PX_cons hD X)).l2
lemma QQ_u (X : Finset s.V) : U2p 0 (QQ' D s X) := U2p.one.sub (PP_u hD X)
lemma QAQ {k : ℤ} {A : M2 s} (X : Finset s.V) (h : U2p k A) : U2p k (QQ' D s X * A * QQ' D s X) := by
  have := ((QQ_u hD X).mul h).mul (QQ_u hD X); rwa [zero_add, add_zero] at this
lemma Cxy_u (x y : s.V) : U2p 0 (Cxy D x y) := by
  unfold Cxy
  exact ((b_up hD x).l1.star.mul (b_up hD y).l2).add ((b_up hD x).l2.star.mul (b_up hD y).l1)
theorem mat_up (ε : ℝ) (hor : Bool) (l : Lt s) : U2p l.src (l.mat D ε hor) := by
  have q := fun X => QX_cons (S := s.V) hD X
  rcases l with a | p | e | p | p | p | p | p
  · exact (U1p.of_cons (((q _).mul (Wh_c a)).mul (q _))).two.smul _
  · exact (U1p.of_cons (((q _).mul (A2_c hD _ _)).mul (q _))).two.smul _
  · have z : ∀ x : s.V, Cons (qq x : M1 s) := fun x => by
      refine Cons.of_entry fun a b h => ?_
      have : a = b := by
        by_contra hc; apply h; unfold qq; rw [emb_entry]
        split_ifs with k
        · refine diagonal_apply_ne _ fun e => hc (funext fun y => ?_)
          by_cases y0 : y = x
          · rw [y0, e]
          · exact k y y0
        · rfl
      rw [this]
    exact (U1p.of_cons (((q _).mul ((Cons.one.smul _).add (((z _).add (z _)).smul _))).mul (q _))).two.smul _
  · have h0 : U1p 0 ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) := (b_up hD _).star.mul (b_up hD _)
    have h1 : U1p 0 (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by split_ifs; exacts [h0, h0.star]
    have r := U1p.of_cons (PX_cons (S := s.V) hD (Xe s p.1))
    exact ((h1.l1.mul (U2p.one.sub r.l2)).add (h1.l2.mul (U2p.one.sub r.l1))).smul _
  · show U2p 0 (if p.1.1.2 = hor then _ else _)
    split_ifs
    · exact QAQ hD _ (Cxy_u hD _ _)
    · exact QAQ hD _ (Cxy_u hD _ _).star.neg
    · exact U2p.zero
  · show U2p (if p.2 then 1 else -1) (QQ' D s {p.1} * tw2 s (if p.2 then (D.bF p.1)ᴴ else D.bF p.1) * QQ' D s {p.1})
    split_ifs
    · exact QAQ hD _ (b_up hD _).star.two
    · exact QAQ hD _ (b_up hD _).two
  · show U2p 0 (if _ then _ else _)
    split_ifs
    · refine (U1p.of_cons ?_).two.smul _
      exact Cons.smul _ (nst_c hD _ _ _ ((Wh_c _).sub ((offX_cons hD _ (Wh_c _)).smul _)))
    · exact U2p.zero
  · show U2p 0 (if _ then _ else _)
    split_ifs
    · exact U2p.zero
    · refine (U1p.of_cons ?_).two.smul _
      exact Cons.smul _ (nst_c hD _ _ _ (offX_cons hD _ (A2_c hD _ _)))
/-- **the letters in the site basis** -/
theorem let_up (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) {β α : s.V → b.Λ} (h : sit b s (l.mat D ε hor) β α ≠ 0) : ∑ x, b.nu' (β x) = ∑ x, b.nu' (α x) + l.src := by
  have N : ∀ (α : s.V → b.Λ) (p), Um b s α p ≠ 0 → ∑ x, b.nu' (α x) = cnt nup p.1 + cnt nup p.2 - 2 * Fintype.card s.V := fun α p hp => by
    have h1 : ∀ x, b.u (α x) (p.1 x, p.2 x) ≠ 0 := fun x hx => hp (by unfold Um; rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero, star_zero])
    rw [Finset.sum_congr rfl fun x _ => (b.hnu _ _ (h1 x)).symm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    unfold HI.cnt; push_cast; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  unfold sit at h; rw [mul_apply] at h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hq; rw [mul_apply] at h1
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have a := mat_up hD ε hor l p q (right_ne_zero_of_mul hp)
  rw [N β p (left_ne_zero_of_mul hp), N α q fun e => right_ne_zero_of_mul hq (by rw [conjTranspose_apply, e, star_zero]), a]; ring
/-- the count of the letter of a success -/
theorem nu_lab (b : SBas D) (a : Letter) : b.nu' (b.lab a) = a.n := by
  obtain ⟨p, hp⟩ : ∃ p, b.u (b.lab a) p ≠ 0 := by by_contra h; push_neg at h; have := b.ortho (b.lab a) (b.lab a); simp [h] at this
  rw [← b.hnu _ p hp]
  have z : ∀ v w : Loc → ℝ, ((v p.1 : ℂ) * w p.2 ≠ 0) → v p.1 ≠ 0 ∧ w p.2 ≠ 0 := fun v w h => ⟨fun c => h (by simp [c]), fun c => h (by simp [c])⟩
  have t22 : (D.v2 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nup p.1 + nup p.2 = 2 := fun h => by rw [(hD.two _ (z _ _ h).1).1, (hD.two _ (z _ _ h).2).1]
  have t44 : (D.v4 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nup p.1 + nup p.2 = 4 := fun h => by rw [(hD.four _ (z _ _ h).1).1, (hD.four _ (z _ _ h).2).1]
  have t42 : (D.v4 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nup p.1 + nup p.2 = 3 := fun h => by rw [(hD.four _ (z _ _ h).1).1, (hD.two _ (z _ _ h).2).1]
  have t24 : (D.v2 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nup p.1 + nup p.2 = 3 := fun h => by rw [(hD.two _ (z _ _ h).1).1, (hD.four _ (z _ _ h).2).1]
  have k : (nup p.1 + nup p.2 : ℕ) = 2 + a.n.toNat := by
    cases a
    · rw [b.he] at hp; exact t22 hp
    · rw [b.hd] at hp; exact t44 hp
    · rw [b.hc] at hp; by_contra c; have c : ¬ nup p.1 + nup p.2 = 3 := c
      apply hp; rw [not_not.1 fun h => c (t42 h), not_not.1 fun h => c (t24 h)]; simp
    · rw [b.hs] at hp; by_contra c; have c : ¬ nup p.1 + nup p.2 = 3 := c
      apply hp; rw [not_not.1 fun h => c (t42 h), not_not.1 fun h => c (t24 h)]; simp
  have k' : (nup p.1 + nup p.2 : ℤ) = 2 + (a.n.toNat : ℤ) := by exact_mod_cast k
  rw [k']; cases a <;> rfl
end letters
end FH.R6
#print axioms FH.R6.let_up
#print axioms FH.R6.nu_lab
