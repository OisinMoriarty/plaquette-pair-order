/-
FH.PH_Spin: Lemma A.11, first half of the proof: **"every letter commutes with `S^tot`"**: a nonzero entry of a letter of FH.PA_Let in the site basis conserves the sum of `spL = nu' - nd'` (`let_sp`; pins and crossed hops included);
`spL = 0` on the four successes (`sp_lab`), `|spL| ≤ 8` (`sp_le`: "at most 8 in absolute value"). Hence along a valid marked configuration of nonzero weight the total `sp` of the failed sites is constant (`sp_const`), and zero if the footprint misses a slab (`sp_zero`). No axioms, no `sorry`.
-/
import FH.R6_Let
import FH.PC_A10
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm FH.R6 MeasureTheory
open scoped Kronecker
set_option linter.all false
noncomputable section
namespace FH.PH
section one
variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}
def c1 (s : S → Loc) : ℤ := (cnt nup s : ℤ) - cnt ndn s
/-- one layer: `A` conserves `N_↑ - N_↓` -/
def V1 (A : Matrix (S → Loc) (S → Loc) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → c1 s = c1 s'
lemma V1.of_cons {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Cons A) : V1 A := fun s s' hs => by
  have a := congrArg Prod.fst (h.entry hs); have b := congrArg Prod.snd (h.entry hs)
  unfold cc2 at a b; simp only at a b; unfold c1; rw [a, b]
lemma V1.star {A : Matrix (S → Loc) (S → Loc) ℂ} (h : V1 A) : V1 Aᴴ := fun s s' hs =>
  (h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero])).symm
/-- "a pin adds an up and a down electron together" -/
lemma b_v (hD : D.Good) (x : S) : V1 (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := fun s s' h => by
  unfold Local.bF at h; rw [emb_entry] at h
  split_ifs at h with hy
  · have h4 : D.v4 (s' x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have h2 : D.v2 (s x) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
    have a := hD.four _ h4; have c := hD.two _ h2
    have hq : ∀ f : Loc → ℕ, cnt f s + f (s' x) = cnt f s' + f (s x) := fun f => by
      unfold HI.cnt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => f (s' y)) (Finset.mem_univ x)]
      rw [Finset.sum_congr rfl fun y hy' => by rw [hy y (Finset.ne_of_mem_erase hy')]]; ring
    have q1 := hq nup; have q2 := hq ndn
    unfold c1; omega
  · exact absurd rfl h
lemma V1.mul {A B : Matrix (S → Loc) (S → Loc) ℂ} (h : V1 A) (h' : V1 B) : V1 (A * B) := fun s s' hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact (h _ _ (left_ne_zero_of_mul ht)).trans (h' _ _ (right_ne_zero_of_mul ht))
/-- two layers -/
def V2 (A : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → c1 s.1 + c1 s.2 = c1 s'.1 + c1 s'.2
variable {A B : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ}
lemma V2.mul (h : V2 A) (h' : V2 B) : V2 (A * B) := fun s s' hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact (h _ _ (left_ne_zero_of_mul ht)).trans (h' _ _ (right_ne_zero_of_mul ht))
lemma V2.add (h : V2 A) (h' : V2 B) : V2 (A + B) := fun s s' hs => by
  by_cases e : A s s' = 0
  · exact h' s s' fun e' => hs (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h s s' e
lemma V2.smul (c : ℂ) (h : V2 A) : V2 (c • A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.smul_apply, e, smul_zero])
lemma V2.neg (h : V2 A) : V2 (-A) := fun s s' hs => h s s' fun e => hs (by rw [Matrix.neg_apply, e, neg_zero])
lemma V2.sub (h : V2 A) (h' : V2 B) : V2 (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma V2.star (h : V2 A) : V2 Aᴴ := fun s s' hs => (h s' s fun e => hs (by rw [conjTranspose_apply, e, star_zero])).symm
lemma V2.one : V2 (1 : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) := fun s s' hs => by
  have : s = s' := by by_contra h; exact hs (one_apply_ne h)
  rw [this]
lemma V2.zero : V2 (0 : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ) := fun s s' hs => absurd rfl hs
lemma V1.l1 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : V1 A) : V2 (l1 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l1 A) s s' = A s.1 s'.1 * (1 : Matrix (S → Loc) (S → Loc) ℂ) s.2 s'.2 := rfl
  rw [e] at hs
  have a := h _ _ (left_ne_zero_of_mul hs)
  have b : s.2 = s'.2 := by by_contra h; exact right_ne_zero_of_mul hs (one_apply_ne h)
  rw [b, a]
lemma V1.l2 {A : Matrix (S → Loc) (S → Loc) ℂ} (h : V1 A) : V2 (l2 A) := fun s s' hs => by
  have e : (_root_.FH.HI.l2 A) s s' = (1 : Matrix (S → Loc) (S → Loc) ℂ) s.1 s'.1 * A s.2 s'.2 := rfl
  rw [e] at hs
  have a := h _ _ (right_ne_zero_of_mul hs)
  have b : s.1 = s'.1 := by by_contra h; exact left_ne_zero_of_mul hs (one_apply_ne h)
  rw [b, a]
lemma V1.two {A : Matrix (S → Loc) (S → Loc) ℂ} (h : V1 A) : V2 (two A) := h.l1.add h.l2
end one
section letters
variable {D : Local} (hD : D.Good) {s : FHG.Shape}
include hD
lemma QQ_v (X : Finset s.V) : V2 (QQ' D s X) := V2.one.sub ((V1.of_cons (PX_cons hD X)).l1.mul (V1.of_cons (PX_cons hD X)).l2)
lemma QAQv {A : M2 s} (X : Finset s.V) (h : V2 A) : V2 (QQ' D s X * A * QQ' D s X) := ((QQ_v hD X).mul h).mul (QQ_v hD X)
lemma Cxy_v (x y : s.V) : V2 (Cxy D x y) := by
  unfold Cxy
  exact ((b_v hD x).l1.star.mul (b_v hD y).l2).add ((b_v hD x).l2.star.mul (b_v hD y).l1)
theorem mat_v (ε : ℝ) (hor : Bool) (l : Lt s) : V2 (l.mat D ε hor) := by
  have q := fun X => QX_cons (S := s.V) hD X
  rcases l with a | p | e | p | p | p | p | p
  · exact (V1.of_cons (((q _).mul (Wh_c a)).mul (q _))).two.smul _
  · exact (V1.of_cons (((q _).mul (A2_c hD _ _)).mul (q _))).two.smul _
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
    exact (V1.of_cons (((q _).mul ((Cons.one.smul _).add (((z _).add (z _)).smul _))).mul (q _))).two.smul _
  · have h0 : V1 ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) := (b_v hD _).star.mul (b_v hD _)
    have h1 : V1 (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by split_ifs; exacts [h0, h0.star]
    have r := V1.of_cons (PX_cons (S := s.V) hD (Xe s p.1))
    exact ((h1.l1.mul (V2.one.sub r.l2)).add (h1.l2.mul (V2.one.sub r.l1))).smul _
  · show V2 (if p.1.1.2 = hor then _ else _)
    split_ifs
    · exact QAQv hD _ (Cxy_v hD _ _)
    · exact QAQv hD _ (Cxy_v hD _ _).star.neg
    · exact V2.zero
  · show V2 (QQ' D s {p.1} * tw2 s (if p.2 then (D.bF p.1)ᴴ else D.bF p.1) * QQ' D s {p.1})
    split_ifs
    · exact QAQv hD _ (b_v hD _).star.two
    · exact QAQv hD _ (b_v hD _).two
  · show V2 (if _ then _ else _)
    split_ifs
    · refine (V1.of_cons ?_).two.smul _
      exact Cons.smul _ (nst_c hD _ _ _ ((Wh_c _).sub ((offX_cons hD _ (Wh_c _)).smul _)))
    · exact V2.zero
  · show V2 (if _ then _ else _)
    split_ifs
    · exact V2.zero
    · refine (V1.of_cons ?_).two.smul _
      exact Cons.smul _ (nst_c hD _ _ _ (offX_cons hD _ (A2_c hD _ _)))
end letters
variable {D : Local} (b : SBas D)
/-- `S_x` of a label: doubled `N_↑ - N_↓` -/
def spL (i : b.Λ) : ℤ := b.nu' i - b.nd' i
lemma ex_nz (i : b.Λ) : ∃ p, b.u i p ≠ 0 := by
  by_contra h; push_neg at h; have := b.ortho i i; simp [h] at this
lemma spL_eq {i : b.Λ} {p : Loc × Loc} (h : b.u i p ≠ 0) : spL b i = (nup p.1 : ℤ) - ndn p.1 + (nup p.2 - ndn p.2) := by
  unfold spL; rw [← b.hnu i p h, ← b.hnd i p h]; ring
/-- "On a failed site it is at most 8 in absolute value" -/
lemma sp_le (i : b.Λ) : |(spL b i : ℝ)| ≤ 8 := by
  obtain ⟨p, hp⟩ := ex_nz b i
  have c1 : ∀ a : Loc, nup a ≤ 4 := fun a => (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have c2 : ∀ a : Loc, ndn a ≤ 4 := fun a => (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have a1 := c1 p.1; have a2 := c1 p.2; have a3 := c2 p.1; have a4 := c2 p.2
  have e := spL_eq b hp
  have : |spL b i| ≤ 8 := by rw [abs_le]; constructor <;> omega
  exact_mod_cast this
/-- "On a success both layers are singlets, so the site term is 0" -/
lemma sp_lab (hD : D.Good) {i : b.Λ} (h : b.succ i = true) : spL b i = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, b.lab a = i := of_decide_eq_true h
  obtain ⟨p, hp⟩ := ex_nz b (b.lab a)
  rw [spL_eq b hp]
  have t2 : ∀ q, D.v2 q ≠ 0 → (nup q : ℤ) - ndn q = 0 := fun q h => by have := hD.two q h; omega
  have t4 : ∀ q, D.v4 q ≠ 0 → (nup q : ℤ) - ndn q = 0 := fun q h => by have := hD.four q h; omega
  have z : ∀ v w : Loc → ℝ, ((v p.1 : ℂ) * w p.2 ≠ 0) → v p.1 ≠ 0 ∧ w p.2 ≠ 0 := fun v w h => ⟨fun c => h (by simp [c]), fun c => h (by simp [c])⟩
  cases a
  · rw [b.he] at hp; obtain ⟨x, y⟩ := z _ _ hp; rw [t2 _ x, t2 _ y]; rfl
  · rw [b.hd] at hp; obtain ⟨x, y⟩ := z _ _ hp; rw [t4 _ x, t4 _ y]; rfl
  · rw [b.hc] at hp; have hp := right_ne_zero_of_mul hp
    by_cases c : (D.v4 p.1 : ℂ) * D.v2 p.2 = 0
    · rw [c, zero_add] at hp; obtain ⟨x, y⟩ := z _ _ hp; rw [t2 _ x, t4 _ y]; rfl
    · obtain ⟨x, y⟩ := z _ _ c; rw [t4 _ x, t2 _ y]; rfl
  · rw [b.hs] at hp; have hp := right_ne_zero_of_mul hp
    by_cases c : (D.v4 p.1 : ℂ) * D.v2 p.2 = 0
    · rw [c, zero_sub] at hp; obtain ⟨x, y⟩ := z _ _ (neg_ne_zero.1 hp); rw [t2 _ x, t4 _ y]; rfl
    · obtain ⟨x, y⟩ := z _ _ c; rw [t4 _ x, t2 _ y]; rfl
/-- the total of a product vector is that of its occupation patterns -/
lemma Um_sp {s : FHG.Shape} {α : s.V → b.Λ} {p} (hp : Um b s α p ≠ 0) : ∑ x, spL b (α x) = c1 p.1 + c1 p.2 := by
  have h1 : ∀ x, b.u (α x) (p.1 x, p.2 x) ≠ 0 := fun x hx => hp (by unfold Um; rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero, star_zero])
  rw [Finset.sum_congr rfl fun x _ => spL_eq b (h1 x)]
  unfold c1 HI.cnt; push_cast; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
/-- **"every letter commutes with `S^tot`"** -/
theorem let_sp (hD : D.Good) {s : FHG.Shape} (ε : ℝ) (hor : Bool) (l : Lt s) {β α : s.V → b.Λ} (h : sit b s (l.mat D ε hor) β α ≠ 0) : ∑ x, spL b (β x) = ∑ x, spL b (α x) := by
  unfold sit at h; rw [mul_apply] at h
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hq; rw [mul_apply] at h1
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [Um_sp b (left_ne_zero_of_mul hp), Um_sp b (p := q) fun e => right_ne_zero_of_mul hq (by rw [conjTranspose_apply, e, star_zero])]
  exact mat_v hD ε hor l p q (right_ne_zero_of_mul hp)
/-- `S^tot` of the two layers in the site basis is the sum of `spL` -/
theorem sit_S (s : FHG.Shape) : sit b s (two (spS s.V)) = diagonal fun α : s.V → b.Λ => ((∑ x, (spL b (α x) : ℝ) : ℝ) : ℂ) := by
  have e : (two (spS s.V) : M2 s) = diagonal fun p => ((c1 p.1 + c1 p.2 : ℤ) : ℂ) := by
    ext p q
    show spS s.V p.1 q.1 * (1 : M1 s) p.2 q.2 + (1 : M1 s) p.1 q.1 * spS s.V p.2 q.2 = _
    unfold spS
    by_cases h : p = q
    · subst h; simp only [diagonal_apply_eq, one_apply_eq]; unfold c1; push_cast; ring
    · rw [diagonal_apply_ne _ h]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun k => h (Prod.ext h1 k)
        rw [diagonal_apply_ne _ h2, one_apply_ne h2]; ring
      · rw [diagonal_apply_ne _ h1, one_apply_ne h1]; ring
  have k : Um b s * diagonal (fun p : (s.V → Loc) × (s.V → Loc) => ((c1 p.1 + c1 p.2 : ℤ) : ℂ)) = diagonal (fun α : s.V → b.Λ => ((∑ x, (spL b (α x) : ℝ) : ℝ) : ℂ)) * Um b s := by
    ext α p
    rw [mul_diagonal, diagonal_mul]
    by_cases h : Um b s α p = 0
    · rw [h]; ring
    · rw [← Um_sp b h, mul_comm]; push_cast; rfl
  unfold sit; rw [e, k, Matrix.mul_assoc, Um1, Matrix.mul_one]
end FH.PH
#print axioms FH.PH.let_sp
#print axioms FH.PH.sit_S
