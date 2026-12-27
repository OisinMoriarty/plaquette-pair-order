/-
FH.HX_Fam: the letters `W_e`, `off W_e`, `S_{1,e}`, `A_2`, `S_2` as interactions, with norms and incident sums (first part of A.3).
-/
import FH.HX_RotI
import FH.HX_Gap

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L]
def mk {ι : Type*} [Fintype ι] (X : ι → Finset (Site L)) (F : ι → FOp L) : IA L := fun Z => ∑ i, if X i = Z then F i else 0
section mk
variable {ι : Type*} [Fintype ι] {X : ι → Finset (Site L)} {F : ι → FOp L} {k : Bool} {f : ℕ → ℝ} {c : ℝ}
lemma ok_mk (h1 : ∀ i, Al (oT L) (X i) false (F i)) (h2 : ∀ i, (X i).Nonempty) (h3 : ∀ i, Cons (F i)) (h4 : ∀ i, if k then Skew (F i) else Herm (F i)) : Ok k (mk X F) := by
  unfold mk; refine ⟨fun Z => .sum _ fun i _ => ?_, Finset.sum_eq_zero fun i _ => if_neg (h2 i).ne_empty, fun Z => .sum _ fun i => ?_, fun Z => ?_⟩
  · split_ifs with e
    · rw [← e]; exact h1 i
    · exact .zero
  · split_ifs
    · exact h3 i
    · exact .zero
  · cases k
    · simp only [Bool.false_eq_true, if_false] at h4 ⊢; refine Herm.sum _ fun i => ?_
      split_ifs
      · exact h4 i
      · exact conjTranspose_zero
    · simp only [if_true] at h4 ⊢; refine Skew.sum _ fun i => ?_
      split_ifs
      · exact h4 i
      · unfold Skew; simp
lemma tot_mk : tot (mk X F) = ∑ i, F i := by
  unfold tot mk; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
lemma nm_mk (h0 : ∀ m, 0 ≤ f m) (h : ∀ x, ∑ i, (if x ∈ X i then f (X i).card * opN (F i) else 0) ≤ c) : Nm f (mk X F) c := fun x => by
  refine le_trans ?_ (h x)
  calc _ ≤ ∑ Z, ∑ i, (if X i = Z then (if x ∈ X i then f (X i).card * opN (F i) else 0) else 0) := by
        refine Finset.sum_le_sum fun Z _ => ?_
        have nn : ∀ i, 0 ≤ (if X i = Z then (if x ∈ X i then f (X i).card * opN (F i) else 0) else 0) := fun i => by
          split_ifs <;> first | exact mul_nonneg (h0 _) (opN_nonneg _) | exact le_rfl
        split_ifs with hx
        · refine (mul_le_mul_of_nonneg_left (opN_sum _ _) (h0 _)).trans ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          by_cases e : X i = Z
          · rw [if_pos e, if_pos e, if_pos (by rw [e]; exact hx), e]
          · rw [if_neg e, if_neg e, opN_zero', mul_zero]
        · exact Finset.sum_nonneg fun i _ => nn i
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
lemma mk_ne {Z : Finset (Site L)} {b : ℕ} (hb : ∀ i, (X i).card ≤ b) (h : mk X F Z ≠ 0) : Z.card ≤ b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : X i = Z
  · rw [← e]; exact hb i
  · rw [if_neg e] at hi; exact absurd rfl hi
end mk

/-! ## counting -/
lemma set_card (e : Link L) : e.set.card ≤ 2 := Finset.card_le_two
lemma set_ne (e : Link L) : e.set.Nonempty := ⟨e.fst, by simp [Link.set]⟩
/-- at most four edges at a site -/
lemma edges_at (x : Site L) {a : ℝ} (ha : 0 ≤ a) : ∑ e : Link L, (if x ∈ e.set then a else 0) ≤ 4 * a := by
  calc _ ≤ ∑ e : Link L, ((if e.1 = x then a else 0) + (if e.1 = x - e1 L e.2 then a else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases h : x ∈ e.set
        · rw [if_pos h]; simp only [Link.set, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · rw [if_pos (show e.1 = x from h.symm)]; split_ifs <;> linarith
          · rw [if_pos (show e.1 = x - e1 L e.2 by rw [h]; unfold Link.snd; abel)]; split_ifs <;> linarith
        · rw [if_neg h]; split_ifs <;> linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_bool]; ring
def Mt (e e' : Link L) : Prop := (e.set ∩ e'.set).Nonempty
instance (e e' : Link L) : Decidable (Mt e e') := by unfold Mt; infer_instance
lemma edges_mt (e : Link L) {a : ℝ} (ha : 0 ≤ a) : ∑ e' : Link L, (if Mt e e' then a else 0) ≤ 8 * a := by
  calc _ ≤ ∑ e' : Link L, ∑ y ∈ e.set, (if y ∈ e'.set then a else 0) := by
        refine Finset.sum_le_sum fun e' _ => ?_
        have nn : ∀ y ∈ e.set, 0 ≤ (if y ∈ e'.set then a else 0) := fun y _ => by split_ifs <;> linarith
        by_cases h : Mt e e'
        · obtain ⟨y, hy⟩ := h; rw [Finset.mem_inter] at hy
          rw [if_pos ⟨y, Finset.mem_inter.mpr hy⟩]
          calc a = if y ∈ e'.set then a else 0 := by rw [if_pos hy.2]
            _ ≤ _ := Finset.single_le_sum nn hy.1
        · rw [if_neg h]; exact Finset.sum_nonneg nn
    _ = ∑ y ∈ e.set, ∑ e' : Link L, (if y ∈ e'.set then a else 0) := Finset.sum_comm
    _ ≤ ∑ y ∈ e.set, 4 * a := Finset.sum_le_sum fun y _ => edges_at y ha
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]; have : (e.set.card : ℝ) ≤ 2 := by exact_mod_cast set_card e
        nlinarith
lemma pairs_at (x : Site L) {a : ℝ} (ha : 0 ≤ a) : ∑ p : Link L × Link L, (if x ∈ p.1.set ∪ p.2.set ∧ Mt p.1 p.2 then a else 0) ≤ 64 * a := by
  have mc : ∀ e e' : Link L, Mt e e' ↔ Mt e' e := fun e e' => by unfold Mt; rw [Finset.inter_comm]
  calc _ ≤ ∑ p : Link L × Link L, ((if x ∈ p.1.set then (if Mt p.1 p.2 then a else 0) else 0) + (if x ∈ p.2.set then (if Mt p.2 p.1 then a else 0) else 0)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have m2 : (if Mt p.2 p.1 then a else 0) = if Mt p.1 p.2 then a else 0 := if_congr (mc _ _) rfl rfl
        rw [m2]
        by_cases h : x ∈ p.1.set ∪ p.2.set ∧ Mt p.1 p.2
        · rw [if_pos h]; simp only [if_pos h.2]
          rcases Finset.mem_union.mp h.1 with h | h
          · rw [if_pos h]; split_ifs <;> linarith
          · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_neg h]; split_ifs <;> linarith
    _ = ∑ e : Link L, (if x ∈ e.set then ∑ e' : Link L, (if Mt e e' then a else 0) else 0) + ∑ e : Link L, (if x ∈ e.set then ∑ e' : Link L, (if Mt e e' then a else 0) else 0) := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type (α₁ := Link L) (α₂ := Link L), Fintype.sum_prod_type_right (α₁ := Link L) (α₂ := Link L)]
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : x ∈ e.set
          · simp only [if_pos h]
          · simp only [if_neg h, Finset.sum_const_zero]
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : x ∈ e.set
          · simp only [if_pos h]
          · simp only [if_neg h, Finset.sum_const_zero]
    _ ≤ 32 * a + 32 * a := by
        have : ∑ e : Link L, (if x ∈ e.set then ∑ e' : Link L, (if Mt e e' then a else 0) else 0) ≤ 32 * a := by
          refine le_trans (Finset.sum_le_sum fun e _ => ?_) ((edges_at x (a := 8 * a) (by positivity)).trans (by linarith))
          split_ifs
          · exact edges_mt e ha
          · exact le_rfl
        exact add_le_add this this
    _ = _ := by ring

/-! ## norms -/
section nrm
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {D : Local}
lemma opN_one {n : Type*} [Fintype n] [DecidableEq n] : opN (1 : Matrix n n ℂ) ≤ 1 := opN_le zero_le_one fun v => by rw [act_one, one_mul]
lemma opN_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : opN (-A) ≤ opN A := by have := opN_smul' (-1) A; simpa using this
lemma cOp_le (ho : Function.Injective o) (x : S) (m : LMode) : opN (cOp o x m) ≤ 1 := by
  refine opN_le zero_le_one fun v => ?_
  have h := c_cd_same o ho x m
  have a := ev_self v (cOp o x m); have b := ev_self v (cOp o x m)ᴴ
  rw [conjTranspose_conjTranspose] at b
  have c : (ev v (cOp o x m * (cOp o x m)ᴴ + (cOp o x m)ᴴ * cOp o x m)).re = ‖v‖^2 := by
    rw [h]; have := ev_self v (1 : Matrix (S → Loc) (S → Loc) ℂ); rwa [conjTranspose_one, one_mul, act_one] at this
  rw [ev_add, Complex.add_re, a, b] at c
  rw [one_mul]; exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp (by nlinarith [sq_nonneg ‖act (cOp o x m)ᴴ v‖])
def cW (r : ℝ) : ℝ := ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ σ : Bool, ‖(Tm r i j : ℂ)‖ * 2
lemma cW_nn (r : ℝ) : 0 ≤ cW r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
lemma hop_le (ho : Function.Injective o) (x y : S) (m k : LMode) : opN ((cOp o x m)ᴴ * cOp o y k) ≤ 1 := by
  refine (opN_mul _ _).trans ?_
  have a := (opN_star_le (cOp o x m)).trans (cOp_le ho x m); have b := cOp_le ho y k
  have := opN_nonneg (cOp o y k); have := opN_nonneg (cOp o x m)ᴴ; nlinarith
lemma Wop_le (ho : Function.Injective o) (r : ℝ) (x y : S) : opN (Wop o r x y) ≤ cW r := by
  unfold Wop cW
  refine (opN_neg _).trans ((opN_sum _ _).trans (Finset.sum_le_sum fun i _ => (opN_sum _ _).trans (Finset.sum_le_sum fun j _ => (opN_sum _ _).trans (Finset.sum_le_sum fun σ _ => ?_))))
  refine (opN_smul' _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h := hop_le ho x y (i,σ) (j,σ)
  exact (opN_add _ _).trans (by have := (opN_star_le ((cOp o x (i,σ))ᴴ * cOp o y (j,σ))).trans h; linarith)
lemma Dop_le (ho : Function.Injective o) (x : S) : opN (Dop o x) ≤ 8 := by
  unfold Dop
  have h : ∀ j : ZMod 4, opN (sgn j.val • (cOp o x (j,true) * cOp o x (j+1,false) - cOp o x (j,false) * cOp o x (j+1,true))) ≤ 2 := fun j => by
    refine (opN_smul' _ _).trans ?_
    have : ‖sgn j.val‖ = 1 := by unfold sgn; rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [this, one_mul]
    have p : ∀ m k, opN (cOp o x m * cOp o x k) ≤ 1 := fun m k => (opN_mul _ _).trans (by
      have a := cOp_le ho x m; have b := cOp_le ho x k; have := opN_nonneg (cOp o x m); have := opN_nonneg (cOp o x k); nlinarith)
    exact (opN_sub _ _).trans (by have := p (j,true) (j+1,false); have := p (j,false) (j+1,true); linarith)
  refine (opN_sum _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
lemma pr_le {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (h1 : Pᴴ = P) (h2 : P * P = P) : opN P ≤ 1 := opN_le zero_le_one fun v => by rw [one_mul]; exact proj_le h1 h2 v
variable (hD : D.Good) (X : Finset S)
include hD
lemma PX_le1 : opN (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) ≤ 1 := pr_le (PX_herm D X) (PX_sq hD X)
lemma QX_le1 : opN (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) ≤ 1 := pr_le (QX_herm D X) (QX_sq hD X)
lemma tri_le {A B C : Matrix (S → Loc) (S → Loc) ℂ} {a b c : ℝ} (ha : opN A ≤ a) (hb : opN B ≤ b) (hc : opN C ≤ c) : opN (A * B * C) ≤ a * b * c := by
  have := opN_nonneg A; have := opN_nonneg B; have := opN_nonneg C
  exact (opN_mul _ _).trans (mul_le_mul ((opN_mul _ _).trans (mul_le_mul ha hb ‹_› (by linarith))) hc ‹_› (mul_nonneg (by linarith) (by linarith)))
lemma offX_le (A : Matrix (S → Loc) (S → Loc) ℂ) : opN (D.offX X A) ≤ 2 * opN A := by
  have a := tri_le hD (PX_le1 hD X) (le_refl (opN A)) (QX_le1 hD X); have b := tri_le hD (QX_le1 hD X) (le_refl (opN A)) (PX_le1 hD X)
  exact (opN_add _ _).trans (by linarith)
lemma SX_le (A : Matrix (S → Loc) (S → Loc) ℂ) : opN (D.SX o X A) ≤ 112 * opN A := by
  have a := tri_le hD (RX_le (o := o) hD X) (le_refl (opN A)) (PX_le1 hD X); have b := tri_le hD (PX_le1 hD X) (le_refl (opN A)) (RX_le (o := o) hD X)
  have := opN_nonneg A
  exact (opN_sub _ _).trans (by norm_num at a b; linarith)
end nrm

/-! ## the letters -/
section let_
variable {D : Local} (hD : D.Good)
def wc' (D : Local) : ℝ := cW D.r
lemma wc_nn (D : Local) : 0 ≤ wc' D := cW_nn _
lemma We_le (e : Link L) : opN (We D L e) ≤ wc' D := Wop_le (oT_inj L) _ _ _
lemma We_al (e : Link L) : Al (oT L) e.set false (We D L e) := .Wop (by simp [Link.set]) (by simp [Link.set]) _
lemma We_cs (e : Link L) : Cons (We D L e) := Wop_cons _ _ _ _
lemma We_hm (e : Link L) : Herm (We D L e) := Wop_herm _ _ _ _
def Be (D : Local) (L : ℕ) [NeZero L] (e : Link L) : FOp L := We D L e - (1/2:ℂ) • D.offX e.set (We D L e)
lemma half_eq : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by push_cast; ring
lemma Be_hm (e : Link L) : Herm (Be D L e) := by unfold Be; rw [half_eq]; exact (We_hm e).sub ((offX_herm D _ (We_hm e)).rsmul _)
include hD
lemma Be_al (e : Link L) : Al (oT L) e.set false (Be D L e) := .sub (We_al e) (.smul _ (.offX hD (We_al e)))
lemma Be_cs (e : Link L) : Cons (Be D L e) := (We_cs e).sub ((offX_cons hD _ (We_cs e)).smul _)
lemma Be_le (e : Link L) : opN (Be D L e) ≤ 2 * wc' D := by
  have a := We_le (D := D) e; have b := offX_le hD e.set (We D L e); have c := opN_smul' (1/2:ℂ) (D.offX e.set (We D L e))
  have : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  rw [this] at c; exact (opN_sub _ _).trans (by linarith)
lemma S1e_al (e : Link L) : Al (oT L) e.set false (S1e D L e) := .SX hD (We_al e)
lemma S1e_le (e : Link L) : opN (S1e D L e) ≤ 112 * wc' D := (SX_le hD _ _).trans (by have := We_le (D := D) e; linarith)
omit hD in
lemma A2_eq (e e' : Link L) : A2 D L e e' = brk (S1e D L e) (Be D L e') := rfl
lemma A2_al (e e' : Link L) : Al (oT L) (e.set ∪ e'.set) false (A2 D L e e') := by
  have a := (S1e_al hD e).mono (Finset.subset_union_left (s₂ := e'.set)); have b := (Be_al hD e').mono (Finset.subset_union_right (s₁ := e.set))
  exact .sub (a.mul' b) (b.mul' a)
lemma A2_cs (e e' : Link L) : Cons (A2 D L e e') := ((S1e_cons hD L e).mul (Be_cs hD e')).sub ((Be_cs hD e').mul (S1e_cons hD L e))
def aB (D : Local) : ℝ := 448 * wc' D ^ 2
omit hD in
lemma aB_nn (D : Local) : 0 ≤ aB D := by unfold aB; positivity
lemma A2_le (e e' : Link L) : opN (A2 D L e e') ≤ aB D := by
  rw [A2_eq]; have a := S1e_le hD e; have b := Be_le hD e'; have := opN_nonneg (S1e D L e); have := opN_nonneg (Be D L e'); have := wc_nn D
  refine (brk_opN _ _).trans ?_; unfold aB
  have : opN (S1e D L e) * opN (Be D L e') ≤ (112 * wc' D) * (2 * wc' D) := mul_le_mul a b ‹_› (by positivity)
  nlinarith
/-- pairs outside contact contribute nothing -/
lemma A2_far {e e' : Link L} (h : ¬ Mt e e') : A2 D L e e' = 0 := by
  have : Disjoint e.set e'.set := by rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hc; exact h (Finset.nonempty_iff_ne_empty.mpr hc)
  rw [A2_eq]; unfold brk; rw [(S1e_al hD e).comm (oT_inj L) this (Be_al hD e'), sub_self]
def pU (p : Link L × Link L) : Finset (Site L) := p.1.set ∪ p.2.set
omit hD in
lemma pU_ne (p : Link L × Link L) : (pU p).Nonempty := (set_ne p.1).mono Finset.subset_union_left
omit hD in
lemma pU_card (p : Link L × Link L) : (pU p).card ≤ 4 := (Finset.card_union_le _ _).trans (by have := set_card p.1; have := set_card p.2; omega)
def F2 (D : Local) (L : ℕ) [NeZero L] (p : Link L × Link L) : FOp L := if Mt p.1 p.2 then D.SX (oT L) (pU p) (A2 D L p.1 p.2) else 0
def iS1 (D : Local) (L : ℕ) [NeZero L] : IA L := mk Link.set (S1e D L)
def iS2 (D : Local) (L : ℕ) [NeZero L] : IA L := mk pU (F2 D L)
omit hD in
lemma tot_S1 : tot (iS1 D L) = S1 D L := tot_mk
omit hD in
lemma tot_S2 : tot (iS2 D L) = S2 D L := by unfold iS2; rw [tot_mk, Fintype.sum_prod_type]; rfl
omit hD in
/-- a family over the edges with norms `≤ a`: incident sum with weight `θ^{|X|}` -/
lemma nm_edge {F : Link L → FOp L} {a θ : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a) (h : ∀ e, opN (F e) ≤ a) : Nm (fun m => θ^m) (mk Link.set F) (4 * (θ^2 * a)) :=
  nm_mk (fun m => by positivity) fun x => (Finset.sum_le_sum fun e _ => by
    split_ifs
    · exact mul_le_mul (pow_le_pow_right₀ hθ (set_card e)) (h e) (opN_nonneg _) (by positivity)
    · exact le_rfl).trans (edges_at x (by positivity))
omit hD in
lemma nm_pair {F : Link L × Link L → FOp L} {a θ : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a) (h : ∀ p, opN (F p) ≤ a) (h' : ∀ p, ¬ Mt p.1 p.2 → F p = 0) : Nm (fun m => θ^m) (mk pU F) (64 * (θ^4 * a)) :=
  nm_mk (fun m => by positivity) fun x => (Finset.sum_le_sum fun p _ => by
    by_cases hm : Mt p.1 p.2
    · by_cases hx : x ∈ pU p
      · rw [if_pos hx, if_pos ⟨hx, hm⟩]; exact mul_le_mul (pow_le_pow_right₀ hθ (pU_card p)) (h p) (opN_nonneg _) (by positivity)
      · rw [if_neg hx, if_neg fun h => hx h.1]
    · rw [h' p hm, opN_zero', mul_zero, ite_self, if_neg fun h => hm h.2]).trans (pairs_at x (by positivity))
def g1 (D : Local) : ℝ := 448 * wc' D
def g2 (D : Local) : ℝ := 7168 * aB D
lemma gn1 : Gn (iS1 D L) (g1 D) := by
  have := wc_nn D
  refine ⟨ok_mk (S1e_al hD) set_ne (S1e_cons hD L) (fun e => by simpa using S1e_skew D L e), fun Y h => (mk_ne (b := 2) set_card h).trans (by norm_num), by unfold g1; positivity, ?_⟩
  have := nm_edge (θ := 1) le_rfl (a := 112 * wc' D) (by positivity) (S1e_le hD (L := L))
  simp only [one_pow, one_mul] at this; refine this.mono (fun _ => le_rfl) (by unfold g1; linarith)
lemma gn2 : Gn (iS2 D L) (g2 D) := by
  have := aB_nn D
  refine ⟨ok_mk (fun p => ?_) pU_ne (fun p => ?_) (fun p => ?_), fun Y h => mk_ne pU_card h, by unfold g2; positivity, ?_⟩
  · unfold F2; split_ifs
    · exact .SX hD (A2_al hD _ _)
    · exact .zero
  · unfold F2; split_ifs
    · exact SX_cons hD _ _ (A2_cs hD _ _)
    · exact .zero
  · simp only [if_true]; unfold F2; split_ifs
    · exact SX_skew D _ _ (A2_herm D L _ _)
    · unfold Skew; simp
  · have := nm_pair (L := L) (θ := 1) le_rfl (F := F2 D L) (a := 112 * aB D) (by positivity) (fun p => by
      unfold F2; split_ifs
      · exact (SX_le hD _ _).trans (by have := A2_le hD p.1 p.2; linarith)
      · rw [opN_zero']; positivity) (fun p h => if_neg h)
    simp only [one_pow, one_mul] at this; refine this.mono (fun _ => le_rfl) (by unfold g2; linarith)
#print axioms gn2
end let_
end FH.HX
