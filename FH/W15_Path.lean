/-
FH.W15_Path. The ordered product about a DIAGONAL kernel, as a sum over state paths (`ck_path`), and the location of a sampling time among
the event times (`cnt_iff`, `samp_prod`). No axioms, no `sorry`.
-/
import FH.W15_Base
import FH.W16_Word
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory FH.W16
open FH.AR (Simp Nt)
noncomputable section
namespace FH.W15
open Classical
variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type*}

theorem tR_cast (t : ℝ) {N : ℕ} (u : Fin (N+1) → ℝ) (j : Fin (N+1)) : tR t u j.castSucc = tR (u (Fin.last N)) (Fin.init u) j := by
  unfold tR
  have hj := j.2
  rw [dif_pos (show ((j.castSucc : Fin (N+2)) : ℕ) < N+1 from hj)]
  by_cases h : (j:ℕ) < N
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; congr 1; exact Fin.ext (by simp; omega)
theorem tL_cast {N : ℕ} (u : Fin (N+1) → ℝ) (j : Fin (N+1)) : tL u j.castSucc = tL (Fin.init u) j := by
  unfold tL
  by_cases h : 0 < (j:ℕ)
  · rw [dif_pos (show 0 < ((j.castSucc : Fin (N+2)) : ℕ) from h), dif_pos h]; rfl
  · rw [dif_neg (show ¬ 0 < ((j.castSucc : Fin (N+2)) : ℕ) from h), dif_neg h]
theorem tR_last (t : ℝ) {N : ℕ} (u : Fin N → ℝ) : tR t u (Fin.last N) = t := by unfold tR; rw [dif_neg (by simp)]
theorem tL_last {N : ℕ} (u : Fin (N+1) → ℝ) : tL u (Fin.last (N+1)) = u (Fin.last N) := by
  unfold tL; rw [dif_pos (by simp)]; rfl

section
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl
/-- **ordered product = sum over the state paths** -/
theorem ck_path (δ : ℝ → ℝ → n → ℂ) (w : ℝ → ι → ℂ) (M : ι → Matrix n n ℂ) (K : ℝ → ℝ → Matrix n n ℂ) (N : ℕ) (l : Fin N → ι) (u : Fin N → ℝ) (t : ℝ)
    (hu : StrictMono u) (u0 : ∀ j, 0 ≤ u j) (ut : ∀ j, u j ≤ t) (t0 : 0 ≤ t) (hK : ∀ t s, s ≤ t → K t s = diagonal (δ t s)) (β α : n) :
    ck K (fun s i => w s i • M i) N l u t β α = ∑ γ : Fin (N+1) → n, if γ 0 = α ∧ γ (Fin.last N) = β then
      (∏ j, δ (tR t u j) (tL u j) (γ j)) * ∏ j : Fin N, (w (u j) (l j) * M (l j) (γ j.succ) (γ j.castSucc)) else 0 := by
  induction N generalizing t β with
  | zero =>
    show K t 0 β α = _
    rw [hK t 0 t0, ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    have e1 : tR t u (0 : Fin 1) = t := tR_last t u
    have e2 : tL u (0 : Fin 1) = 0 := by unfold tL; rw [dif_neg (by simp)]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [Fin.isValue, e1, e2, diagonal_apply]
    rw [Finset.sum_eq_single β (fun κ _ h => if_neg fun h' => h h'.2) (by simp)]
    by_cases h : β = α
    · simp [h]
      exact (congrFun (congrArg₂ δ e1 e2) _).symm
    · simp [h]
  | succ N ih =>
    have lt : ∀ j : Fin N, (Fin.init u : Fin N → ℝ) j ≤ u (Fin.last N) := fun j => (hu (Fin.castSucc_lt_last j)).le
    show (K t (u (Fin.last N)) * (w (u (Fin.last N)) (l (Fin.last N)) • M (l (Fin.last N))) * ck K _ N (Fin.init l) (Fin.init u) (u (Fin.last N))) β α = _
    rw [hK t _ (ut _), Matrix.mul_apply, ← (Fin.snocEquiv fun _ : Fin (N+2) => n).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single β (fun κ _ h => Finset.sum_eq_zero fun γ _ => if_neg fun h' => h (by simpa [Fin.snocEquiv] using h'.2)) (by simp)]
    have e : ∀ κ, ck K (fun s i => w s i • M i) N (Fin.init l) (Fin.init u) (u (Fin.last N)) κ α = _ := fun κ =>
      ih (Fin.init l) (Fin.init u) (u (Fin.last N)) (fun i j h => hu (Fin.castSucc_lt_castSucc_iff.2 h)) (fun j => u0 _) lt (u0 _) κ
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have z0 : (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) 0 = γ 0 := by
      rw [show (0 : Fin (N+2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    have zl : (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) (Fin.last (N+1)) = β := Fin.snoc_last _ _
    show _ = if (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) 0 = α ∧ (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) (Fin.last (N+1)) = β then
      (∏ j, δ (tR t u j) (tL u j) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j)) *
        ∏ j : Fin (N+1), (w (u j) (l j) * M (l j) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j.succ) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j.castSucc)) else 0
    rw [z0, zl, Finset.sum_eq_single (γ (Fin.last N)) (fun κ _ h => by rw [if_neg fun h' => h h'.2.symm, mul_zero]) (by simp)]
    by_cases h : γ 0 = α
    · rw [if_pos ⟨h, rfl⟩, if_pos ⟨h, rfl⟩]
      have s1 : ∀ j : Fin N, (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j.castSucc.succ = γ j.succ := fun j => by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      have s2 : (Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) (Fin.last N).succ = β := by rw [Fin.succ_last]; exact zl
      have p1 := Fin.prod_univ_castSucc (n := N+1) fun j => δ (tR t u j) (tL u j) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j)
      have p2 := Fin.prod_univ_castSucc (n := N) fun j => (w (u j) (l j) * M (l j) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j.succ) ((Fin.snoc (α := fun _ => n) γ β : Fin (N+2) → n) j.castSucc))
      simp only [Fin.snoc_castSucc, tR_cast, tL_cast, zl, tR_last, tL_last] at p1
      simp only [Fin.snoc_castSucc, s1, s2] at p2
      simp only [Fin.snoc_castSucc] at p2 ⊢
      rw [p1, p2, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.init]
      ring
    · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1, mul_zero]

end

/-! ## where a sampling time lies -/
theorem nt_iff {N : ℕ} {u : Fin N → ℝ} (hu : StrictMono u) (s : ℝ) (k : Fin N) : u k ≤ s ↔ (k:ℕ) < Nt u s := by
  unfold Nt
  constructor
  · intro h
    have : (Finset.univ.filter fun j : Fin N => j ≤ k) ⊆ Finset.univ.filter fun j => u j ≤ s := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact (hu.monotone hj).trans h
    have := Finset.card_le_card this
    rw [show (Finset.univ.filter fun j : Fin N => j ≤ k) = Finset.Iic k from by ext; simp, Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have : (Finset.univ.filter fun j => u j ≤ s) ⊆ Finset.univ.filter fun j : Fin N => j < k := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hjk; exact hn ((hu.monotone (not_lt.1 hjk)).trans hj)
    have := Finset.card_le_card this
    rw [show (Finset.univ.filter fun j : Fin N => j < k) = Finset.Iio k from by ext; simp, Fin.card_Iio] at this
    omega

theorem cnt_iff {N : ℕ} {u : Fin N → ℝ} (hu : StrictMono u) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s < t) (j : Fin (N+1)) :
    (tL u j ≤ s ∧ s < tR t u j) ↔ j = cnt u s := by
  have hj := j.2
  have c : ((cnt u s : Fin (N+1)) : ℕ) = Nt u s := rfl
  have cl := (cnt u s).2
  rw [c] at cl
  have a1 : tL u j ≤ s ↔ (j:ℕ) ≤ Nt u s := by
    unfold tL
    split_ifs with h
    · rw [nt_iff hu]; show (j:ℕ) - 1 < _ ↔ _; omega
    · exact ⟨fun _ => by omega, fun _ => h0⟩
  have a2 : s < tR t u j ↔ Nt u s ≤ (j:ℕ) := by
    unfold tR
    split_ifs with h
    · rw [← not_le, nt_iff hu]; show ¬ (j:ℕ) < _ ↔ _; omega
    · exact ⟨fun _ => by omega, fun _ => h1⟩
  rw [a1, a2, Fin.ext_iff, c]; omega

theorem samp_prod {N : ℕ} {u : Fin N → ℝ} (hu : StrictMono u) {t : ℝ} {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i < t) (g : Fin m → n → ℂ) (γ : Fin (N+1) → n) :
    (∏ j, ∏ i, if tL u j ≤ b i ∧ b i < tR t u j then g i (γ j) else 1) = ∏ i, g i (γ (cnt u (b i))) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [cnt_iff hu (hb i).1 (hb i).2]
  rw [Finset.prod_ite_eq' Finset.univ (cnt u (b i)) fun j => g i (γ j), if_pos (Finset.mem_univ _)]
#print axioms ck_path
#print axioms samp_prod
end FH.W15
