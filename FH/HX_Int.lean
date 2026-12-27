/-
FH.HX_Int: interactions `Φ : X ↦ Φ_X` on the torus, weighted local norms, commutators (Lemma A.2 with weights), iterated commutators,
and the rotation of an interaction by `e^{ηS}` with all errors local.  The infinite series of the text is replaced by a finite one:
the tail after `N` commutators is one letter on the whole torus, as small as we like at fixed `L`.
-/
import FH.HX_Al
import FH.HX_Tay

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L]
abbrev IA (L : ℕ) := Finset (Site L) → FOp L
def tot (Φ : IA L) : FOp L := ∑ X, Φ X
/-- `sup_x ∑_{X∋x} f(|X|)‖Φ_X‖ ≤ c` -/
def Nm (f : ℕ → ℝ) (Φ : IA L) (c : ℝ) : Prop := ∀ x, ∑ X, (if x ∈ X then f X.card * opN (Φ X) else 0) ≤ c
/-- even, local, conserving both counts, no letter on the empty set; Hermitian (`k = false`) or anti-Hermitian (`k = true`) -/
structure Ok (k : Bool) (Φ : IA L) : Prop where
  al : ∀ X, Al (oT L) X false (Φ X)
  emp : Φ ∅ = 0
  cs : ∀ X, Cons (Φ X)
  sy : ∀ X, if k then Skew (Φ X) else Herm (Φ X)
variable {Φ Φ' Ψ : IA L} {k : Bool} {f : ℕ → ℝ} {c c' s : ℝ}
lemma opN_zero' {n : Type*} [Fintype n] [DecidableEq n] : opN (0 : Matrix n n ℂ) = 0 := by
  refine le_antisymm (opN_le le_rfl fun v => ?_) (opN_nonneg _)
  have := act_smul (0:ℂ) (0 : Matrix n n ℂ) v; rw [zero_smul, zero_smul] at this; rw [this]; simp
lemma opN_smul' {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) (A : Matrix n n ℂ) : opN (z • A) ≤ ‖z‖ * opN A :=
  opN_le (by have := opN_nonneg A; positivity) fun v => by rw [act_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_act_le _ _) (norm_nonneg _)
lemma opN_sum {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℂ) : opN (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opN (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opN_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (opN_add _ _).trans (by linarith)
lemma Nm.mono {g : ℕ → ℝ} (h : Nm g Φ c) (hf : ∀ m, f m ≤ g m) (hc : c ≤ c') : Nm f Φ c' := fun x =>
  (Finset.sum_le_sum fun X _ => by split_ifs; exacts [mul_le_mul_of_nonneg_right (hf _) (opN_nonneg _), le_rfl]).trans ((h x).trans hc)
lemma Nm.add (h : Nm f Φ c) (h' : Nm f Φ' c') (h0 : ∀ m, 0 ≤ f m) : Nm f (fun X => Φ X + Φ' X) (c + c') := fun x => by
  refine le_trans ?_ (add_le_add (h x) (h' x)); rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (opN_add _ _) (h0 _)
  · simp
lemma Nm.smul (h : Nm f Φ c) (h0 : ∀ m, 0 ≤ f m) (z : ℝ) (hz : 0 ≤ z) : Nm f (fun X => (z:ℂ) • Φ X) (z * c) := fun x => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) hz); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs
  · have := mul_le_mul_of_nonneg_left (opN_smul' (z:ℂ) (Φ X)) (h0 X.card); rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz] at this; linarith
  · simp
lemma Nm.sum {ι : Type*} (t : Finset ι) {F : ι → IA L} {c : ι → ℝ} (h : ∀ i ∈ t, Nm f (F i) (c i)) (h0 : ∀ m, 0 ≤ f m) : Nm f (fun X => ∑ i ∈ t, F i X) (∑ i ∈ t, c i) := fun x => by
  refine le_trans ?_ (Finset.sum_le_sum fun i hi => h i hi x); rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun X _ => ?_
  split_ifs
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (opN_sum _ _) (h0 _)
  · simp
lemma Ok.add (h : Ok k Φ) (h' : Ok k Φ') : Ok k fun X => Φ X + Φ' X := by
  refine ⟨fun X => (h.al X).add (h'.al X), by simp only [h.emp, h'.emp, add_zero], fun X => (h.cs X).add (h'.cs X), fun X => ?_⟩
  have a := h.sy X; have b := h'.sy X
  cases k
  · simp only [Bool.false_eq_true, if_false] at a b ⊢; exact a.add b
  · simp only [if_true] at a b ⊢; unfold Skew at *; rw [conjTranspose_add, a, b, neg_add]
lemma Ok.smul (h : Ok k Φ) (z : ℝ) : Ok k fun X => (z:ℂ) • Φ X := by
  refine ⟨fun X => (h.al X).smul _, by simp only [h.emp, smul_zero], fun X => (h.cs X).smul _, fun X => ?_⟩
  have a := h.sy X
  cases k
  · simp only [Bool.false_eq_true, if_false] at a ⊢; exact a.rsmul z
  · simp only [if_true] at a ⊢; exact a.rsmul z
lemma Ok.zero : Ok k (fun _ => 0 : IA L) := by
  refine ⟨fun X => .zero, rfl, fun X => Cons.zero, fun X => ?_⟩
  cases k <;> simp [Skew, Herm]
lemma Ok.sum {ι : Type*} (t : Finset ι) {F : ι → IA L} (h : ∀ i ∈ t, Ok k (F i)) : Ok k fun X => ∑ i ∈ t, F i X := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma tot_add : tot (fun X => Φ X + Φ' X) = tot Φ + tot Φ' := Finset.sum_add_distrib
lemma tot_smul (z : ℂ) : tot (fun X => z • Φ X) = z • tot Φ := (Finset.smul_sum).symm
lemma tot_sum {ι : Type*} (t : Finset ι) (F : ι → IA L) : tot (fun X => ∑ i ∈ t, F i X) = ∑ i ∈ t, tot (F i) := Finset.sum_comm

/-- `[Ψ,Φ]` with sets `Y ∪ X`, `Y ∩ X ≠ ∅` -/
def br (Ψ Φ : IA L) : IA L := fun Z => ∑ Y, ∑ X, if Y ∪ X = Z ∧ (Y ∩ X).Nonempty then brk (Ψ Y) (Φ X) else 0
lemma brk_sum {n ι κ : Type*} [Fintype n] [DecidableEq n] (s : Finset ι) (t : Finset κ) (A : ι → Matrix n n ℂ) (B : κ → Matrix n n ℂ) :
    brk (∑ i ∈ s, A i) (∑ j ∈ t, B j) = ∑ i ∈ s, ∑ j ∈ t, brk (A i) (B j) := by
  unfold brk; rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := t), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
lemma tot_br {k' : Bool} (h : Ok k Ψ) (h' : Ok k' Φ) : tot (br Ψ Φ) = brk (tot Ψ) (tot Φ) := by
  unfold tot br; rw [brk_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (Y ∪ X)]
  · split_ifs with hc
    · rfl
    · have : Disjoint Y X := by rw [Finset.disjoint_iff_inter_eq_empty]; by_contra e; exact hc ⟨rfl, Finset.nonempty_iff_ne_empty.mpr e⟩
      unfold brk; rw [(h.al Y).comm (oT_inj L) this (h'.al X), sub_self]
  · intro Z _ hZ; rw [if_neg fun e => hZ e.1.symm]
  · intro e; exact absurd (Finset.mem_univ _) e
lemma Ok.br (h : Ok true Ψ) (h' : Ok false Φ) : Ok false (FH.HX.br Ψ Φ) := by
  have key : ∀ Y X, Al (oT L) (Y ∪ X) false (brk (Ψ Y) (Φ X)) ∧ Cons (brk (Ψ Y) (Φ X)) ∧ Herm (brk (Ψ Y) (Φ X)) := fun Y X => by
    have a := (h.al Y).mono (Finset.subset_union_left (s₂ := X)); have b := (h'.al X).mono (Finset.subset_union_right (s₁ := Y))
    have c := h.sy Y; have d := h'.sy X; simp only [if_true, Bool.false_eq_true, if_false] at c d
    refine ⟨(a.mul' b).sub (b.mul' a), ((h.cs Y).mul (h'.cs X)).sub ((h'.cs X).mul (h.cs Y)), ?_⟩
    unfold Herm brk; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, show (Ψ Y)ᴴ = -Ψ Y from c, show (Φ X)ᴴ = Φ X from d]; simp only [mul_neg, neg_mul]; abel
  refine ⟨fun Z => .sum _ fun Y _ => .sum _ fun X _ => ?_, ?_, fun Z => .sum _ fun Y => .sum _ fun X => ?_, fun Z => ?_⟩
  · split_ifs with e
    · rw [← e.1]; exact (key Y X).1
    · exact .zero
  · unfold FH.HX.br; refine Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun X _ => if_neg fun e => ?_
    obtain ⟨z, hz⟩ := e.2; have := Finset.mem_union_left X (Finset.mem_inter.mp hz).1; rw [e.1] at this; simp at this
  · split_ifs
    · exact (key Y X).2.1
    · exact .zero
  · simp only [Bool.false_eq_true, if_false]; refine Herm.sum _ fun Y => Herm.sum _ fun X => ?_
    split_ifs
    · exact (key Y X).2.2
    · simp [Herm]
/-- Lemma A.2 with weights; `|Y| ≤ 4` for the letters of `Ψ` -/
theorem Nm_br (hs : Nm (fun _ => 1) Ψ s) (h4 : ∀ Y, Ψ Y ≠ 0 → Y.card ≤ 4) (h0 : ∀ m, 0 ≤ f m) (hm : Monotone f) (hs0 : 0 ≤ s) (hc0 : 0 ≤ c)
    (h : Nm (fun m => (m + 4) * f (m + 3)) Φ c) : Nm f (br Ψ Φ) (4 * s * c) := by
  intro x
  let a : Finset (Site L) → ℝ := fun Y => opN (Ψ Y)
  let b : Finset (Site L) → ℝ := fun X => f (X.card + 3) * opN (Φ X)
  have a0 : ∀ Y, 0 ≤ a Y := fun Y => opN_nonneg _
  have b0 : ∀ X, 0 ≤ b X := fun X => mul_nonneg (h0 _) (opN_nonneg _)
  have meet : ∀ (g : Finset (Site L) → ℝ) (C : ℝ), (∀ X, 0 ≤ g X) → (∀ x, ∑ X, (if x ∈ X then g X else 0) ≤ C) → ∀ Y : Finset (Site L),
      ∑ X, (if (Y ∩ X).Nonempty then g X else 0) ≤ Y.card * C := fun g C g0 hg Y => by
    calc _ ≤ ∑ X, ∑ y ∈ Y, (if y ∈ X then g X else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          have nn : ∀ y ∈ Y, 0 ≤ (if y ∈ X then g X else 0) := fun y _ => by split_ifs; exacts [g0 X, le_rfl]
          split_ifs with e
          · obtain ⟨y, hy⟩ := e; rw [Finset.mem_inter] at hy
            calc g X = if y ∈ X then g X else 0 := by rw [if_pos hy.2]
              _ ≤ _ := Finset.single_le_sum nn hy.1
          · exact Finset.sum_nonneg nn
      _ = ∑ y ∈ Y, ∑ X, (if y ∈ X then g X else 0) := Finset.sum_comm
      _ ≤ ∑ y ∈ Y, C := Finset.sum_le_sum fun y _ => hg y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have sa : ∀ x, ∑ Y, (if x ∈ Y then a Y else 0) ≤ s := fun x => by have := hs x; simpa using this
  have sb : ∀ x, ∑ X, (if x ∈ X then b X else 0) ≤ c / 4 := fun x => by
    rw [le_div_iff₀ (by norm_num), Finset.sum_mul]; refine le_trans (Finset.sum_le_sum fun X _ => ?_) (h x)
    split_ifs
    · have := b0 X; have : (0:ℝ) ≤ X.card := Nat.cast_nonneg _; simp only [b] at *; nlinarith
    · simp
  have step : ∀ Y X, (if x ∈ Y ∪ X ∧ (Y ∩ X).Nonempty then f (Y ∪ X).card * opN (brk (Ψ Y) (Φ X)) else 0) ≤
      2 * ((if x ∈ X then b X else 0) * (if (X ∩ Y).Nonempty then a Y else 0) + (if x ∈ Y then a Y else 0) * (if (Y ∩ X).Nonempty then b X else 0)) := by
    intro Y X
    rw [Finset.inter_comm X Y]
    split_ifs with e e1 e2 e3 e4 e5 e6 e7
    all_goals try (exact absurd e.2 (by assumption))
    all_goals try (have := a0 Y; have := b0 X; positivity)
    all_goals
      have hb : f (Y ∪ X).card * opN (brk (Ψ Y) (Φ X)) ≤ 2 * (a Y * b X) := by
        by_cases hz : Ψ Y = 0
        · rw [hz]; unfold brk; rw [zero_mul, mul_zero, sub_zero, opN_zero', mul_zero]; have := a0 Y; have := b0 X; positivity
        have h1 : (Y ∪ X).card ≤ X.card + 3 := by
          have := Finset.card_union_add_card_inter Y X; have := Finset.card_pos.mpr e.2; have := h4 Y hz; omega
        calc _ ≤ f (X.card + 3) * (2 * (opN (Ψ Y) * opN (Φ X))) := mul_le_mul (hm h1) (brk_opN _ _) (opN_nonneg _) (h0 _)
          _ = _ := by simp only [a, b]; ring
      have := mul_nonneg (a0 Y) (b0 X)
      first
        | linarith
        | (rcases Finset.mem_union.mp e.1 with h | h <;> first | exact absurd h (by assumption) | linarith)
  have e1 : ∑ Z, (if x ∈ Z then f Z.card * opN (br Ψ Φ Z) else 0) ≤ ∑ Y, ∑ X, if x ∈ Y ∪ X ∧ (Y ∩ X).Nonempty then f (Y ∪ X).card * opN (brk (Ψ Y) (Φ X)) else 0 := by
    calc _ ≤ ∑ Z, ∑ Y, ∑ X, (if Y ∪ X = Z then (if x ∈ Y ∪ X ∧ (Y ∩ X).Nonempty then f (Y ∪ X).card * opN (brk (Ψ Y) (Φ X)) else 0) else 0) := by
          refine Finset.sum_le_sum fun Z _ => ?_
          have nn : ∀ Y X, 0 ≤ (if Y ∪ X = Z then (if x ∈ Y ∪ X ∧ (Y ∩ X).Nonempty then f (Y ∪ X).card * opN (brk (Ψ Y) (Φ X)) else 0) else 0) := fun Y X => by
            split_ifs <;> first | exact mul_nonneg (h0 _) (opN_nonneg _) | exact le_rfl
          split_ifs with hx
          · refine (mul_le_mul_of_nonneg_left ((opN_sum _ _).trans (Finset.sum_le_sum fun Y _ => opN_sum _ _)) (h0 _)).trans ?_
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun Y _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun X _ => ?_
            by_cases e : Y ∪ X = Z
            · subst e; by_cases e2 : (Y ∩ X).Nonempty
              · rw [if_pos ⟨rfl, e2⟩, if_pos rfl, if_pos ⟨hx, e2⟩]
              · rw [if_neg fun h => e2 h.2, opN_zero', mul_zero, if_pos rfl, if_neg fun h => e2 h.2]
            · rw [if_neg fun h => e h.1, opN_zero', mul_zero, if_neg e]
          · exact Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun X _ => nn Y X
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  refine e1.trans ((Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun X _ => step Y X).trans ?_)
  simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have p1 : ∑ Y, ∑ X, (if x ∈ X then b X else 0) * (if (X ∩ Y).Nonempty then a Y else 0) ≤ s * c := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ X, s * (if x ∈ X then (X.card + 4) * f (X.card + 3) * opN (Φ X) else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          rw [← Finset.mul_sum]
          split_ifs
          · have := mul_le_mul_of_nonneg_left (meet a s a0 sa X) (b0 X)
            have h2 : b X * (X.card * s) ≤ s * ((X.card + 4) * f (X.card + 3) * opN (Φ X)) := by
              have := mul_nonneg hs0 (b0 X); simp only [b] at *; nlinarith
            linarith
          · simp
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h x) hs0
  have p2 : ∑ Y, ∑ X, (if x ∈ Y then a Y else 0) * (if (Y ∩ X).Nonempty then b X else 0) ≤ s * c := by
    calc _ ≤ ∑ Y, (if x ∈ Y then a Y else 0) * c := by
          refine Finset.sum_le_sum fun Y _ => ?_
          rw [← Finset.mul_sum]
          split_ifs
          · by_cases hz : Ψ Y = 0
            · have : a Y = 0 := by simp only [a]; rw [hz, opN_zero']
              rw [this]; simp
            refine mul_le_mul_of_nonneg_left ((meet b (c/4) b0 sb Y).trans ?_) (a0 Y)
            have : (Y.card : ℝ) ≤ 4 := by exact_mod_cast h4 Y hz
            nlinarith
          · simp
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sa x) hc0
  simp only [← Finset.mul_sum] at p2
  linarith
end FH.HX
