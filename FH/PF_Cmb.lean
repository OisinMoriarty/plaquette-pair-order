/-
FH.PF_Cmb: the counting of Theorem C.5, abstractly. `swap`: double counting with weights; `cntA`: a family with a finite index set is counted once by the lists with weight `1/N!`;
`merge`: ordered lists of true labels and of dummies, with weight `1/(n! m!)`, are the lists of particles with weight `1/N!` (Step 1). No axioms, no `sorry`.
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Fintype.Perm
open scoped ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.PF
open Classical
/-- double counting -/
theorem swap {X Y : Type*} (a : X → ℝ≥0) (b : Y → ℝ≥0) (r : X → Y → ℕ) (φ : X → ℂ) (ψ : Y → ℂ)
    (h1 : ∀ x, φ x ≠ 0 → ∑' y, (b y : ℝ≥0∞) * r x y = 1) (h2 : ∀ y, ψ y ≠ 0 → ∑' x, (a x : ℝ≥0∞) * r x y = 1)
    (h : ∀ x y, r x y ≠ 0 → φ x = ψ y) (s : ∑' x, (a x : ℝ≥0∞) * ‖φ x‖ₑ ≠ ⊤) :
    ∑' y, (b y : ℝ≥0∞) * ‖ψ y‖ₑ = ∑' x, (a x : ℝ≥0∞) * ‖φ x‖ₑ ∧ ∑' x, ((a x : ℝ) : ℂ) * φ x = ∑' y, ((b y : ℝ) : ℂ) * ψ y := by
  have e1 : ∀ x, ∑' y, (a x : ℝ≥0∞) * b y * r x y * ‖φ x‖ₑ = (a x : ℝ≥0∞) * ‖φ x‖ₑ := fun x => by
    by_cases h0 : φ x = 0
    · simp [h0]
    · rw [show (fun y => (a x : ℝ≥0∞) * b y * r x y * ‖φ x‖ₑ) = fun y => ((a x : ℝ≥0∞) * ‖φ x‖ₑ) * (b y * r x y) from funext fun y => by ring, ENNReal.tsum_mul_left, h1 x h0, mul_one]
  have c : ∀ x y, (r x y : ℝ≥0∞) * ‖φ x‖ₑ = r x y * ‖ψ y‖ₑ := fun x y => by
    by_cases h0 : r x y = 0
    · simp [h0]
    · rw [h x y h0]
  have e2 : ∀ y, ∑' x, (a x : ℝ≥0∞) * b y * r x y * ‖φ x‖ₑ = (b y : ℝ≥0∞) * ‖ψ y‖ₑ := fun y => by
    have : ∀ x, (a x : ℝ≥0∞) * b y * r x y * ‖φ x‖ₑ = ((b y : ℝ≥0∞) * ‖ψ y‖ₑ) * (a x * r x y) := fun x => by rw [mul_assoc, c]; ring
    simp only [this]
    by_cases h0 : ψ y = 0
    · simp [h0]
    · rw [ENNReal.tsum_mul_left, h2 y h0, mul_one]
  have e3 : ∑' x, ∑' y, (a x : ℝ≥0∞) * b y * r x y * ‖φ x‖ₑ = ∑' x, (a x : ℝ≥0∞) * ‖φ x‖ₑ := tsum_congr e1
  refine ⟨by rw [← e3, ENNReal.tsum_comm]; exact (tsum_congr e2).symm, ?_⟩
  let f : X × Y → ℂ := fun p => ((a p.1 : ℝ) : ℂ) * ((b p.2 : ℝ) : ℂ) * (r p.1 p.2 : ℂ) * φ p.1
  have nf : ∀ p, ‖f p‖ₑ = (a p.1 : ℝ≥0∞) * b p.2 * r p.1 p.2 * ‖φ p.1‖ₑ := fun p => by
    have n1 : ∀ t : ℝ≥0, ‖((t : ℝ) : ℂ)‖ₑ = (t : ℝ≥0∞) := fun t => by
      rw [← ofReal_norm]; rw [show ‖((t : ℝ) : ℂ)‖ = t from (Complex.norm_real _).trans (Real.norm_of_nonneg t.2)]; exact ENNReal.ofReal_coe_nnreal
    have n2 : ∀ n : ℕ, ‖(n : ℂ)‖ₑ = (n : ℝ≥0∞) := fun n => by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    simp only [f, enorm_mul, n1, n2]
  have sf : Summable f := by
    refine Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    have : ∀ p, ((‖f p‖₊ : ℝ≥0) : ℝ≥0∞) = (a p.1 : ℝ≥0∞) * b p.2 * r p.1 p.2 * ‖φ p.1‖ₑ := nf
    simp only [this]
    rw [ENNReal.tsum_prod', e3]; exact s
  have t1 : ∀ x, ∑' y, f (x, y) = ((a x : ℝ) : ℂ) * φ x := fun x => by
    by_cases h0 : φ x = 0
    · simp [f, h0]
    · have k : ∑' y, ((b y * r x y : ℝ≥0) : ℝ) = 1 := by
        have h := h1 x h0
        have : ∀ y, (b y : ℝ≥0∞) * r x y = ((b y * r x y : ℝ≥0) : ℝ≥0∞) := fun y => by push_cast; rfl
        simp only [this] at h
        have s' : Summable fun y => (b y * r x y : ℝ≥0) := ENNReal.tsum_coe_ne_top_iff_summable.1 (by rw [h]; exact ENNReal.one_ne_top)
        rw [← ENNReal.coe_tsum s', ENNReal.coe_eq_one] at h
        rw [← NNReal.coe_tsum, h]; rfl
      calc _ = ∑' y, (((a x : ℝ) : ℂ) * φ x) * (((b y * r x y : ℝ≥0) : ℝ) : ℂ) := tsum_congr fun y => by simp only [f]; push_cast; ring
        _ = _ := by rw [tsum_mul_left, ← Complex.ofReal_tsum, k, Complex.ofReal_one, mul_one]
  have t2 : ∀ y, ∑' x, f (x, y) = ((b y : ℝ) : ℂ) * ψ y := fun y => by
    have c' : ∀ x, f (x, y) = (((b y : ℝ) : ℂ) * ψ y) * (((a x * r x y : ℝ≥0) : ℝ) : ℂ) := fun x => by
      simp only [f]
      by_cases h0 : r x y = 0
      · simp [h0]
      · rw [h x y h0]; push_cast; ring
    simp only [c']
    by_cases h0 : ψ y = 0
    · simp [h0]
    · have k : ∑' x, ((a x * r x y : ℝ≥0) : ℝ) = 1 := by
        have h := h2 y h0
        have : ∀ x, (a x : ℝ≥0∞) * r x y = ((a x * r x y : ℝ≥0) : ℝ≥0∞) := fun y => by push_cast; rfl
        simp only [this] at h
        have s' : Summable fun x => (a x * r x y : ℝ≥0) := ENNReal.tsum_coe_ne_top_iff_summable.1 (by rw [h]; exact ENNReal.one_ne_top)
        rw [← ENNReal.coe_tsum s', ENNReal.coe_eq_one] at h
        rw [← NNReal.coe_tsum, h]; rfl
      rw [tsum_mul_left, ← Complex.ofReal_tsum, k, Complex.ofReal_one, mul_one]
  calc _ = ∑' x, ∑' y, f (x, y) := tsum_congr fun x => (t1 x).symm
    _ = ∑' y, ∑' x, f (x, y) := (Summable.tsum_comm (f := fun x y => f (x, y)) sf).symm
    _ = _ := tsum_congr t2

/-- lists -/
abbrev Ls (P : Type*) := Σ N : ℕ, Fin N → P
def wf (N : ℕ) : ℝ≥0 := (N.factorial : ℝ≥0)⁻¹
lemma wf_mul (N : ℕ) : (wf N : ℝ≥0∞) * N.factorial = 1 := by
  have : (N.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  unfold wf; rw [ENNReal.coe_inv this]; push_cast
  exact ENNReal.inv_mul_cancel (by exact_mod_cast N.factorial_ne_zero) (ENNReal.natCast_ne_top _)
/-- number of ways to read the family `f` as the list `x` -/
def rd {P I : Type*} (x : Ls P) (f : I → P) : ℕ := Nat.card {σ : I ≃ Fin x.1 // x.2 ∘ σ = f}
lemma rd_ne {P I : Type*} {x : Ls P} {f : I → P} (h : rd x f ≠ 0) : ∃ σ : I ≃ Fin x.1, x.2 ∘ σ = f := by
  haveI : Nonempty {σ : I ≃ Fin x.1 // x.2 ∘ σ = f} := (Nat.card_ne_zero.1 h).1
  exact ⟨_, (Classical.arbitrary {σ : I ≃ Fin x.1 // x.2 ∘ σ = f}).2⟩
lemma card_sub {α : Type*} [Fintype α] (p : α → Prop) : ((Nat.card {a // p a} : ℕ) : ℝ≥0∞) = ∑ a, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]; push_cast; rfl
lemma ite_c {p q : Prop} (i : Decidable p) (j : Decidable q) (h : p ↔ q) : (@ite ℝ≥0∞ p i 1 0) = @ite _ q j 1 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun k => hp (h.2 k)]
theorem cntA {P I : Type*} [Fintype I] (f : I → P) : ∑' x : Ls P, (wf x.1 : ℝ≥0∞) * rd x f = 1 := by
  rw [ENNReal.tsum_sigma']
  have e : ∀ N, ∑' p : Fin N → P, (wf N : ℝ≥0∞) * rd ⟨N, p⟩ f = wf N * Fintype.card (I ≃ Fin N) := fun N => by
    rw [ENNReal.tsum_mul_left]; congr 1
    have : ∀ p : Fin N → P, (rd ⟨N, p⟩ f : ℝ≥0∞) = ∑ σ : I ≃ Fin N, if p = f ∘ σ.symm then 1 else 0 := fun p => by
      unfold rd; rw [card_sub]
      refine Finset.sum_congr rfl fun σ _ => ite_c _ _ ?_
      exact ⟨fun h => funext fun i => by have := congrFun h (σ.symm i); simpa using this, fun h => funext fun i => by have := congrFun h (σ i); simpa using this⟩
    simp only [this]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [tsum_ite_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [e]
  rw [tsum_eq_single (Fintype.card I)]
  · rw [Fintype.card_equiv (Fintype.equivFin I)]; exact wf_mul _
  · intro N hN
    haveI : IsEmpty (I ≃ Fin N) := ⟨fun σ => hN (by rw [Fintype.card_congr σ, Fintype.card_fin])⟩
    simp
/-- the same with the family as the list and the list as the family -/
lemma cntA' {P I : Type*} [Fintype I] (f : I → P) : ∑' x : Ls P, (wf x.1 : ℝ≥0∞) * Nat.card {σ : Fin x.1 ≃ I // f ∘ σ = x.2} = 1 := by
  rw [← cntA f]
  refine tsum_congr fun x => ?_
  congr 2; unfold rd
  exact Nat.card_congr ⟨fun s => ⟨s.1.symm, funext fun i => by have := congrFun s.2 (s.1.symm i); simpa using this.symm⟩, fun s => ⟨s.1.symm, funext fun i => by have := congrFun s.2 (s.1.symm i); simpa using this.symm⟩, fun s => by simp, fun s => by simp⟩
/-! ## Step 1: merging true labels and dummies -/
section merge
variable {A B : Type*}
def mrg (y : Ls A × Ls B) : Fin y.1.1 ⊕ Fin y.2.1 → A ⊕ B := Sum.elim (Sum.inl ∘ y.1.2) (Sum.inr ∘ y.2.2)
theorem cntM (x : Ls (A ⊕ B)) : ∑' y : Ls A × Ls B, ((wf y.1.1 * wf y.2.1 : ℝ≥0) : ℝ≥0∞) * rd x (mrg y) = 1 := by
  obtain ⟨N, p⟩ := x
  let q : Fin N → Prop := fun i => (p i).isLeft = true
  let fa : {i // q i} → A := fun i => (p i.1).getLeft i.2
  have hb : ∀ i : {i // ¬ q i}, (p i.1).isRight = true := fun i => by
    have := i.2; simp only [q] at this; cases h : p i.1 <;> simp_all
  let fb : {i // ¬ q i} → B := fun i => (p i.1).getRight (hb i)
  have ka : ∀ i, p i.1 = Sum.inl (fa i) := fun i => (Sum.inl_getLeft _ _).symm
  have kb : ∀ i, p i.1 = Sum.inr (fb i) := fun i => (Sum.inr_getRight _ _).symm
  have key : ∀ y : Ls A × Ls B, rd ⟨N, p⟩ (mrg y) = Nat.card {σ : Fin y.1.1 ≃ {i // q i} // fa ∘ σ = y.1.2} * Nat.card {σ : Fin y.2.1 ≃ {i // ¬ q i} // fb ∘ σ = y.2.2} := by
    rintro ⟨⟨n, a⟩, ⟨m, b⟩⟩
    rw [← Nat.card_prod]; symm; unfold rd
    dsimp only
    refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨(Equiv.sumCongr s.1.1 s.2.1).trans (Equiv.sumCompl q), ?_⟩) ⟨fun s s' h => ?_, fun ⟨σ, h⟩ => ?_⟩)
    · funext i; rcases i with i | i
      · have := congrFun s.1.2 i; simp only [Function.comp] at this
        simp only [Function.comp, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, mrg, Sum.elim_inl]; rw [ka, this]
      · have := congrFun s.2.2 i; simp only [Function.comp] at this
        simp only [Function.comp, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, mrg, Sum.elim_inr]; rw [kb, this]
    · have h := congrArg Subtype.val h
      refine Prod.ext (Subtype.ext (Equiv.ext fun i => Subtype.ext ?_)) (Subtype.ext (Equiv.ext fun i => Subtype.ext ?_))
      · simpa using congrArg (fun σ : Fin n ⊕ Fin m ≃ Fin N => σ (.inl i)) h
      · simpa using congrArg (fun σ : Fin n ⊕ Fin m ≃ Fin N => σ (.inr i)) h
    · have l1 : ∀ i, p (σ (.inl i)) = .inl (a i) := fun i => congrFun h (.inl i)
      have l2 : ∀ i, p (σ (.inr i)) = .inr (b i) := fun i => congrFun h (.inr i)
      have q1 : ∀ i, q (σ (.inl i)) := fun i => by simp only [q, l1]; rfl
      have q2 : ∀ i, ¬ q (σ (.inr i)) := fun i => by simp only [q, l2]; simp
      let s1 : Fin n ≃ {i // q i} := Equiv.ofBijective (fun i => ⟨σ (.inl i), q1 i⟩) ⟨fun i j e => Sum.inl_injective (σ.injective (congrArg Subtype.val e)), fun ⟨i, hi⟩ => by
        obtain ⟨u, rfl⟩ := σ.surjective i
        rcases u with u | u
        · exact ⟨u, rfl⟩
        · exact absurd hi (q2 u)⟩
      let s2 : Fin m ≃ {i // ¬ q i} := Equiv.ofBijective (fun i => ⟨σ (.inr i), q2 i⟩) ⟨fun i j e => Sum.inr_injective (σ.injective (congrArg Subtype.val e)), fun ⟨i, hi⟩ => by
        obtain ⟨u, rfl⟩ := σ.surjective i
        rcases u with u | u
        · exact absurd (q1 u) hi
        · exact ⟨u, rfl⟩⟩
      refine ⟨(⟨s1, funext fun i => ?_⟩, ⟨s2, funext fun i => ?_⟩), Subtype.ext (Equiv.ext fun i => ?_)⟩
      · exact Sum.inl_injective ((ka (s1 i)).symm.trans (l1 i))
      · exact Sum.inr_injective ((kb (s2 i)).symm.trans (l2 i))
      · rcases i with i | i <;> simp [s1, s2]
  have : ∀ y : Ls A × Ls B, ((wf y.1.1 * wf y.2.1 : ℝ≥0) : ℝ≥0∞) * rd ⟨N, p⟩ (mrg y) = ((wf y.1.1 : ℝ≥0∞) * Nat.card {σ : Fin y.1.1 ≃ {i // q i} // fa ∘ σ = y.1.2}) * ((wf y.2.1 : ℝ≥0∞) * Nat.card {σ : Fin y.2.1 ≃ {i // ¬ q i} // fb ∘ σ = y.2.2}) := fun y => by
    rw [key]; push_cast; ring
  simp only [this]
  rw [ENNReal.tsum_prod', ← cntA' fa]
  refine tsum_congr fun a => ?_
  dsimp only
  rw [ENNReal.tsum_mul_left]
  exact (congrArg _ (cntA' fb)).trans (mul_one _)
/-- **Step 1**: the lists of particles -/
theorem merge (φ : ∀ {I : Type} [Fintype I], (I → A ⊕ B) → ℂ) (inv : ∀ {I I' : Type} [Fintype I] [Fintype I'] (σ : I ≃ I') (p : I' → A ⊕ B), φ (p ∘ σ) = φ p)
    (s : ∑' x : Ls (A ⊕ B), (wf x.1 : ℝ≥0∞) * ‖φ x.2‖ₑ ≠ ⊤) :
    ∑' y : Ls A × Ls B, ((wf y.1.1 * wf y.2.1 : ℝ≥0) : ℝ≥0∞) * ‖φ (mrg y)‖ₑ = ∑' x : Ls (A ⊕ B), (wf x.1 : ℝ≥0∞) * ‖φ x.2‖ₑ ∧
    ∑' x : Ls (A ⊕ B), ((wf x.1 : ℝ) : ℂ) * φ x.2 = ∑' y : Ls A × Ls B, (((wf y.1.1 * wf y.2.1 : ℝ≥0) : ℝ) : ℂ) * φ (mrg y) :=
  swap (fun x : Ls (A ⊕ B) => wf x.1) (fun y : Ls A × Ls B => wf y.1.1 * wf y.2.1) (fun x y => rd x (mrg y)) (fun x => φ x.2) (fun y => φ (mrg y))
    (fun x _ => cntM x) (fun y _ => cntA (mrg y)) (fun x y h => by obtain ⟨σ, e⟩ := rd_ne h; dsimp only; rw [← e, inv]) s
end merge
/-! ## Step 2: components -/
section comp
variable {P : Type*} (adj : P → P → Prop)
/-- connected list -/
def Con {n : ℕ} (c : Fin n → P) : Prop := ∀ i j, Relation.ReflTransGen (fun a b => adj (c a) (c b)) i j
/-- connected nonempty lists -/
abbrev Cls := {c : Ls P // 1 ≤ c.1 ∧ Con adj c.2}
/-- families of connected lists without an edge between two of them -/
abbrev Fms := {C : Ls (Cls adj) // ∀ i j, i ≠ j → ∀ a b, ¬ adj ((C.2 i).1.2 a) ((C.2 j).1.2 b)}
variable {adj}
def flt {K : ℕ} (C : Fin K → Cls adj) : (Σ k, Fin (C k).1.1) → P := fun s => (C s.1).1.2 s.2
def wF (C : Ls (Cls adj)) : ℝ≥0 := wf C.1 * ∏ k, wf (C.2 k).1.1
variable (hs : ∀ a b, adj a b → adj b a)
section one
variable {N : ℕ} (p : Fin N → P)
def Rl (i j : Fin N) : Prop := Relation.ReflTransGen (fun a b => adj (p a) (p b)) i j
include hs in
lemma Rl_eq : Equivalence (Rl (adj := adj) p) := ⟨fun _ => .refl, fun h => Relation.ReflTransGen.symmetric (fun a b h => hs _ _ h) h, fun h h' => h.trans h'⟩
def Q : Type := Quotient ⟨_, Rl_eq hs p⟩
def cl (i : Fin N) : Q hs p := Quotient.mk ⟨_, Rl_eq hs p⟩ i
lemma cl_eq {i j : Fin N} : cl hs p i = cl hs p j ↔ Rl (adj := adj) p i j := ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := ⟨_, Rl_eq hs p⟩) h⟩
lemma cl_surj (q : Q hs p) : ∃ i, cl hs p i = q := Quotient.exists_rep q
instance : Fintype (Q hs p) := Fintype.ofSurjective (cl hs p) (cl_surj hs p)
/-- a numbering of the components and of the members of each -/
abbrev Md := Σ K : ℕ, Σ n : Fin K → ℕ, Σ e : Fin K ≃ Q hs p, ∀ k, Fin (n k) ≃ {i // cl hs p i = e k}
lemma fib_con {n : ℕ} {q : Q hs p} (τ : Fin n ≃ {i // cl hs p i = q}) : Con adj fun j => p (τ j) := fun a b => by
  have h : Rl (adj := adj) p (τ a) (τ b) := (cl_eq hs p).1 ((τ a).2.trans (τ b).2.symm)
  have key : ∀ i j, Rl (adj := adj) p i j → ∀ (hi : cl hs p i = q), ∃ hj : cl hs p j = q, Relation.ReflTransGen (fun a b => adj (p (τ a)) (p (τ b))) (τ.symm ⟨i, hi⟩) (τ.symm ⟨j, hj⟩) := by
    intro i j h
    induction h with
    | refl => exact fun hi => ⟨hi, .refl⟩
    | @tail b c h1 h2 ih =>
      intro hi
      obtain ⟨hb, r⟩ := ih hi
      have hc : cl hs p c = q := by rw [← hb]; exact ((cl_eq hs p).2 (.single h2)).symm
      exact ⟨hc, r.tail (by simpa using h2)⟩
  obtain ⟨_, r⟩ := key _ _ h (τ a).2
  simpa using r
lemma fib_pos {n : ℕ} {q : Q hs p} (τ : Fin n ≃ {i // cl hs p i = q}) : 1 ≤ n := by
  obtain ⟨i, hi⟩ := cl_surj hs p q
  exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact (τ.symm ⟨i, hi⟩).elim0
def mdC (m : Md hs p) : Fms adj := ⟨⟨m.1, fun k => ⟨⟨m.2.1 k, fun j => p (m.2.2.2 k j)⟩, fib_pos hs p (m.2.2.2 k), fib_con hs p (m.2.2.2 k)⟩⟩, fun i j hij a b h => by
  have := (cl_eq hs p).2 (Relation.ReflTransGen.single h)
  rw [(m.2.2.2 i a).2, (m.2.2.2 j b).2] at this
  exact hij (m.2.2.1.injective this)⟩
def mdS (m : Md hs p) : (Σ k, Fin (m.2.1 k)) ≃ Fin N := (Equiv.sigmaCongrRight m.2.2.2).trans ((Equiv.sigmaCongrLeft (β := fun q => {i // cl hs p i = q}) m.2.2.1).trans (Equiv.sigmaFiberEquiv (cl hs p)))
lemma mdS_ap (m : Md hs p) (k j) : mdS hs p m ⟨k, j⟩ = (m.2.2.2 k j).1 := rfl
/-- the pairs (family, way to read it as `p`) -/
def mdF (m : Md hs p) : Σ C : Fms adj, {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2} := ⟨mdC hs p m, ⟨mdS hs p m, funext fun ⟨k, j⟩ => rfl⟩⟩
lemma mdF_inj : Function.Injective (mdF hs p) := by
  rintro ⟨K, n, e, τ⟩ ⟨K', n', e', τ'⟩ h
  have hC : mdC hs p ⟨K, n, e, τ⟩ = mdC hs p ⟨K', n', e', τ'⟩ := congrArg Sigma.fst h
  have hC1 := congrArg Subtype.val hC
  obtain rfl : K = K' := congrArg Sigma.fst hC1
  have hC2 := eq_of_heq (Sigma.mk.inj hC1).2
  obtain rfl : n = n' := funext fun k => congrArg (fun c : Cls adj => c.1.1) (congrFun hC2 k)
  have key : ∀ k j, (τ k j).1 = (τ' k j).1 := by
    have g : ∀ (a b : Σ C : Fms adj, {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2}), a = b → ∀ (k : ℕ) (j : ℕ) (h1 : ∃ (hk : k < a.1.1.1), j < (a.1.1.2 ⟨k, hk⟩).1.1) (h2 : ∃ (hk : k < b.1.1.1), j < (b.1.1.2 ⟨k, hk⟩).1.1),
        a.2.1 ⟨⟨k, h1.1⟩, ⟨j, h1.2⟩⟩ = b.2.1 ⟨⟨k, h2.1⟩, ⟨j, h2.2⟩⟩ := by rintro a _ rfl k j _ _; rfl
    exact fun k j => g _ _ h k.1 j.1 ⟨k.2, j.2⟩ ⟨k.2, j.2⟩
  obtain rfl : e = e' := Equiv.ext fun k => by
    have p1 := fib_pos hs p (τ k)
    rw [← (τ k ⟨0, p1⟩).2, ← (τ' k ⟨0, p1⟩).2, key]
  obtain rfl : τ = τ' := funext fun k => Equiv.ext fun j => Subtype.ext (key k j)
  rfl
lemma mdF_surj : Function.Surjective (mdF hs p) := by
  rintro ⟨⟨⟨K, C⟩, hC⟩, σ, hσ⟩
  dsimp only at σ hσ hC
  have pσ : ∀ k j, p (σ ⟨k, j⟩) = (C k).1.2 j := fun k j => congrFun hσ ⟨k, j⟩
  have same : ∀ k j j', cl hs p (σ ⟨k, j⟩) = cl hs p (σ ⟨k, j'⟩) := fun k j j' => by
    refine (cl_eq hs p).2 ?_
    have := (C k).2.2 j j'
    unfold Rl
    induction this with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (by rw [pσ, pσ]; exact h)
  have stay : ∀ i i', Rl (adj := adj) p i i' → (σ.symm i).1 = (σ.symm i').1 := fun i i' h => by
    induction h with
    | refl => rfl
    | @tail b c _ h ih =>
      rw [ih]; by_contra hn
      refine hC _ _ hn (σ.symm b).2 (σ.symm c).2 ?_
      rw [← pσ, ← pσ]; simpa using h
  let e0 : Fin K → Q hs p := fun k => cl hs p (σ ⟨k, ⟨0, (C k).2.1⟩⟩)
  have he : ∀ k j, cl hs p (σ ⟨k, j⟩) = e0 k := fun k j => same k j _
  have be : Function.Bijective e0 := by
    refine ⟨fun k k' h => by simpa using stay _ _ ((cl_eq hs p).1 h), fun q => ?_⟩
    obtain ⟨i, rfl⟩ := cl_surj hs p q
    exact ⟨(σ.symm i).1, by rw [← he _ (σ.symm i).2]; simp⟩
  let e := Equiv.ofBijective e0 be
  let τ : ∀ k, Fin (C k).1.1 ≃ {i // cl hs p i = e k} := fun k => Equiv.ofBijective (fun j => ⟨σ ⟨k, j⟩, he k j⟩) ⟨fun j j' h => by
      have := σ.injective (congrArg Subtype.val h); simpa using this, fun ⟨i, hi⟩ => by
      have h1 : (σ.symm i).1 = k := by
        have := stay _ _ ((cl_eq hs p).1 (hi.trans (he k ⟨0, (C k).2.1⟩).symm)); simpa using this
      obtain ⟨⟨k', j⟩, rfl⟩ := σ.surjective i
      simp only [Equiv.symm_apply_apply] at h1; subst h1
      exact ⟨j, rfl⟩⟩
  refine ⟨⟨K, fun k => (C k).1.1, e, τ⟩, ?_⟩
  have h1 : mdC hs p ⟨K, fun k => (C k).1.1, e, τ⟩ = ⟨⟨K, C⟩, hC⟩ := by
    refine Subtype.ext ?_
    show (⟨K, _⟩ : Ls (Cls adj)) = ⟨K, C⟩
    congr 1; funext k; refine Subtype.ext ?_
    show (⟨(C k).1.1, fun j => p (σ ⟨k, j⟩)⟩ : Ls P) = (C k).1
    simp only [pσ]
  have g : ∀ (D : Fms adj) (hD : D = ⟨⟨K, C⟩, hC⟩) (s : {σ : (Σ k, Fin (D.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt D.1.2}),
      (∀ (k : ℕ) (j : ℕ) (h1 : ∃ (hk : k < D.1.1), j < (D.1.2 ⟨k, hk⟩).1.1) (h2 : ∃ (hk : k < K), j < (C ⟨k, hk⟩).1.1), s.1 ⟨⟨k, h1.1⟩, ⟨j, h1.2⟩⟩ = σ ⟨⟨k, h2.1⟩, ⟨j, h2.2⟩⟩) →
      (⟨D, s⟩ : Σ C : Fms adj, {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2}) = ⟨⟨⟨K, C⟩, hC⟩, ⟨σ, hσ⟩⟩ := by
    rintro _ rfl ⟨s, hs'⟩ h
    congr 2
    exact Equiv.ext fun ⟨k, j⟩ => h k.1 j.1 ⟨k.2, j.2⟩ ⟨k.2, j.2⟩
  exact g _ h1 _ fun k j _ _ => rfl
include hs in
/-- **every list has weight one in the families of its components** -/
theorem cntC : ∑' C : Fms adj, (wF C.1 : ℝ≥0∞) * Nat.card {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2} = 1 := by
  have e1 : ∀ C : Fms adj, (wF C.1 : ℝ≥0∞) * Nat.card {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2} = ∑' s : {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2}, (wF C.1 : ℝ≥0∞) := fun C => by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
  simp only [e1]
  rw [← ENNReal.tsum_sigma' (f := fun s : Σ C : Fms adj, {σ : (Σ k, Fin (C.1.2 k).1.1) ≃ Fin N // p ∘ σ = flt C.1.2} => (wF s.1.1 : ℝ≥0∞)),
    ← (Equiv.ofBijective _ ⟨mdF_inj hs p, mdF_surj hs p⟩).tsum_eq]
  show ∑' m : Md hs p, ((wf m.1 * ∏ k, wf (m.2.1 k) : ℝ≥0) : ℝ≥0∞) = 1
  rw [ENNReal.tsum_sigma']
  have e2 : ∀ K : ℕ, ∑' m : (Σ n : Fin K → ℕ, Σ e : Fin K ≃ Q hs p, ∀ k, Fin (n k) ≃ {i // cl hs p i = e k}), ((wf K * ∏ k, wf (m.1 k) : ℝ≥0) : ℝ≥0∞) = wf K * Fintype.card (Fin K ≃ Q hs p) := fun K => by
    rw [ENNReal.tsum_sigma']
    have : ∀ n : Fin K → ℕ, ∑' m : (Σ e : Fin K ≃ Q hs p, ∀ k, Fin (n k) ≃ {i // cl hs p i = e k}), ((wf K * ∏ k, wf (n k) : ℝ≥0) : ℝ≥0∞) =
        ∑ e : Fin K ≃ Q hs p, (wf K : ℝ≥0∞) * ∏ k, (wf (n k) * Fintype.card (Fin (n k) ≃ {i // cl hs p i = e k}) : ℝ≥0∞) := fun n => by
      rw [ENNReal.tsum_sigma', tsum_fintype]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, Finset.prod_mul_distrib]; push_cast; ring
    rw [tsum_congr this, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    have one : ∀ e : Fin K ≃ Q hs p, ∑' n : Fin K → ℕ, (wf K : ℝ≥0∞) * ∏ k, (wf (n k) * Fintype.card (Fin (n k) ≃ {i // cl hs p i = e k}) : ℝ≥0∞) = wf K := fun e => by
      rw [ENNReal.tsum_mul_left, tsum_eq_single fun k => Fintype.card {i // cl hs p i = e k}]
      · rw [Finset.prod_eq_one, mul_one]
        intro k _
        rw [Fintype.card_equiv (Fintype.equivFin {i // cl hs p i = e k}).symm, Fintype.card_fin]; exact wf_mul _
      · intro n hn
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hn
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        haveI : IsEmpty (Fin (n k) ≃ {i // cl hs p i = e k}) := ⟨fun σ => hk (by rw [← Fintype.card_congr σ, Fintype.card_fin])⟩
        simp
    refine (Finset.sum_congr rfl fun e _ => one e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  simp only [e2]
  rw [tsum_eq_single (Fintype.card (Q hs p))]
  · rw [Fintype.card_equiv (Fintype.equivFin (Q hs p)).symm, Fintype.card_fin]; exact wf_mul _
  · intro K hK
    haveI : IsEmpty (Fin K ≃ Q hs p) := ⟨fun σ => hK (by rw [← Fintype.card_congr σ, Fintype.card_fin])⟩
    simp
end one
include hs in
/-- **Step 2**: lists of particles are families of connected lists, with the weight `1/n!` in each -/
theorem clust (φ : ∀ {I : Type} [Fintype I], (I → P) → ℂ) (inv : ∀ {I I' : Type} [Fintype I] [Fintype I'] (σ : I ≃ I') (p : I' → P), φ (p ∘ σ) = φ p)
    (s : ∑' x : Ls P, (wf x.1 : ℝ≥0∞) * ‖φ x.2‖ₑ ≠ ⊤) :
    ∑' C : Fms adj, (wF C.1 : ℝ≥0∞) * ‖φ (flt C.1.2)‖ₑ = ∑' x : Ls P, (wf x.1 : ℝ≥0∞) * ‖φ x.2‖ₑ ∧
    ∑' x : Ls P, ((wf x.1 : ℝ) : ℂ) * φ x.2 = ∑' C : Fms adj, ((wF C.1 : ℝ) : ℂ) * φ (flt C.1.2) :=
  swap (fun x : Ls P => wf x.1) (fun C : Fms adj => wF C.1) (fun x C => rd x (flt C.1.2)) (fun x => φ x.2) (fun C => φ (flt C.1.2))
    (fun x _ => cntC hs x.2) (fun C _ => cntA (flt C.1.2)) (fun x C h => by obtain ⟨σ, e⟩ := rd_ne h; dsimp only; rw [← e, inv]) s
end comp
end FH.PF
#print axioms FH.PF.clust
#print axioms FH.PF.swap
#print axioms FH.PF.merge
