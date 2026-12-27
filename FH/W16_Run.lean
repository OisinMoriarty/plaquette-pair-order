/-
FH.W16_Run. The word expansion for letters that act as partial functions: the state path is determined by its start (`sum_run`).
`gz`: weight of a list of letters with times, from `α` at `t0` to `β` at `T` (complex form of `PD.go`, letter weights may depend on the state).
`tra`: the state at a time. No axioms, no `sorry`.
-/
import FH.W16_Word
import FH.PC_A8
import FH.PD_Go
open MeasureTheory Matrix FH.AR FH.C86Z FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section
variable {K It : Type} [Fintype K] (F : It → K → Option K) (m : It → K → ℂ) (A : K → ℝ)
def gz : List (ℝ × It) → ℝ → K → ℝ → K → ℂ
  | [], t0, α, T, β => if α = β then Complex.exp (-(((T - t0) * A α : ℝ) : ℂ)) else 0
  | (s, x) :: l, t0, α, T, β => Complex.exp (-(((s - t0) * A α : ℝ) : ℂ)) * m x α * (F x α).elim 0 fun γ => gz l s γ T β
def tra : List (ℝ × It) → K → ℝ → K
  | [], α, _ => α
  | (s, x) :: l, α, t => if s ≤ t then tra l ((F x α).getD α) t else α
/-- start of the j-th interval, from t0 -/
def tLg (t0 : ℝ) {n : ℕ} (u : Fin n → ℝ) (j : Fin (n+1)) : ℝ := if h : 0 < (j:ℕ) then u ⟨j - 1, by have := j.2; omega⟩ else t0
def wmg (t0 β : ℝ) (M : It → Matrix K K ℂ) {n : ℕ} (l : Fin n → It) (u : Fin n → ℝ) (γ : Fin (n+1) → K) : ℂ :=
  Complex.exp (-((∑ j, (tR β u j - tLg t0 u j) * A (γ j) : ℝ) : ℂ)) * ∏ j : Fin n, M (l j) (γ j.succ) (γ j.castSucc)
lemma tR_succ (β : ℝ) {n : ℕ} (u : Fin (n+1) → ℝ) (j : Fin (n+1)) : tR β u j.succ = tR β (Fin.tail u) j := by
  unfold tR
  by_cases h : (j:ℕ) < n
  · rw [dif_pos h, dif_pos (show ((j.succ : Fin (n+2)):ℕ) < n+1 by simp [h])]; rfl
  · rw [dif_neg h, dif_neg (show ¬ ((j.succ : Fin (n+2)):ℕ) < n+1 by simpa using h)]
lemma tL_succ (t0 : ℝ) {n : ℕ} (u : Fin (n+1) → ℝ) (j : Fin (n+1)) : tLg t0 u j.succ = tLg (u 0) (Fin.tail u) j := by
  unfold tLg
  rw [dif_pos (show 0 < ((j.succ : Fin (n+2)):ℕ) by simp)]
  by_cases h : 0 < (j:ℕ)
  · rw [dif_pos h]; unfold Fin.tail; congr 1; ext; simp; omega
  · rw [dif_neg h]; congr 1; refine Fin.ext ?_; show (j:ℕ) + 1 - 1 = 0; omega
lemma wmg_cons (t0 β : ℝ) (M : It → Matrix K K ℂ) {n : ℕ} (l : Fin (n+1) → It) (u : Fin (n+1) → ℝ) (α : K) (γ : Fin (n+1) → K) :
    wmg A t0 β M l u (Fin.cons α γ : Fin (n+2) → K) = Complex.exp (-(((u 0 - t0) * A α : ℝ) : ℂ)) * M (l 0) (γ 0) α * wmg A (u 0) β M (Fin.tail l) (Fin.tail u) γ := by
  unfold wmg
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [tR_succ, tL_succ, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.castSucc_succ]
  have a : tR β u 0 = u 0 := dif_pos (by simp)
  have b : tLg t0 u 0 = t0 := dif_neg (by simp)
  rw [a, b, Complex.ofReal_add, neg_add, Complex.exp_add]
  unfold Fin.tail; ring
variable {F m}
theorem sum_run {M : It → Matrix K K ℂ} (hM : ∀ x γ α, M x γ α = if F x α = some γ then m x α else 0) (β : K) (T : ℝ) :
    ∀ (n : ℕ) (l : Fin n → It) (u : Fin n → ℝ) (t0 : ℝ) (α : K) (Φ : (ℝ → K) → ℂ), StrictMono u →
      (∑ γ : Fin (n+1) → K, if γ 0 = α ∧ γ (Fin.last n) = β then wmg A t0 T M l u γ * Φ (fun t => γ (cnt u t)) else 0) =
        gz F m A (List.ofFn fun k => (u k, l k)) t0 α T β * Φ (tra F (List.ofFn fun k => (u k, l k)) α)
  | 0, l, u, t0, α, Φ, _ => by
    have c : ∀ (γ : Fin 1 → K) t, γ (cnt u t) = γ 0 := fun γ t => congrArg γ (Subsingleton.elim (α := Fin 1) _ _)
    rw [Finset.sum_eq_single (fun _ => α)]
    · have e : wmg A t0 T M l u (fun _ => α) = Complex.exp (-(((T - t0) * A α : ℝ) : ℂ)) := by
        unfold wmg tR tLg; simp
      rw [e]; simp only [true_and, List.ofFn_zero, gz]
      split_ifs
      · rfl
      · rw [zero_mul]
    · intro γ _ h; refine if_neg fun q => h ?_
      funext i; rw [← q.1]; exact congrArg γ (Subsingleton.elim (α := Fin 1) _ _)
    · exact fun h => absurd (Finset.mem_univ _) h
  | n+1, l, u, t0, α, Φ, hu => by
    have hu' : StrictMono (Fin.tail u) := fun i j k => hu (Fin.succ_lt_succ_iff.2 k)
    rw [← (Fin.consEquiv fun _ : Fin (n+2) => K).sum_comp, Fintype.sum_prod_type]
    have tr : ∀ (κ : K) (γ : Fin (n+1) → K), (fun t => (Fin.cons κ γ : Fin (n+2) → K) (cnt u t)) = fun t => if u 0 ≤ t then γ (cnt (Fin.tail u) t) else κ := fun κ γ => by
      funext t
      split_ifs with h
      · have : cnt u t = (cnt (Fin.tail u) t).succ := Fin.ext (FH.PC.A8.Nt_ge h)
        rw [this, Fin.cons_succ]
      · have : cnt u t = 0 := Fin.ext (FH.PC.A8.Nt_lt hu (not_le.1 h))
        rw [this, Fin.cons_zero]
    have e1 : ∀ (κ : K) (γ : Fin (n+1) → K), (Fin.consEquiv fun _ : Fin (n+2) => K) (κ, γ) = (Fin.cons κ γ : Fin (n+2) → K) := fun _ _ => rfl
    simp only [e1, tr, Fin.cons_zero, wmg_cons]
    rw [Finset.sum_eq_single α (fun κ _ h => Finset.sum_eq_zero fun γ _ => if_neg fun q => h q.1) (fun h => absurd (Finset.mem_univ _) h)]
    have la : ∀ γ : Fin (n+1) → K, (Fin.cons α γ : Fin (n+2) → K) (Fin.last (n+1)) = γ (Fin.last n) := fun γ => by
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [la, true_and]
    rw [List.ofFn_succ]
    show _ = Complex.exp (-(((u 0 - t0) * A α : ℝ) : ℂ)) * m (l 0) α * ((F (l 0) α).elim 0 fun γ => gz F m A (List.ofFn fun k => (u k.succ, l k.succ)) (u 0) γ T β) * _
    cases hF : F (l 0) α with
    | none =>
      refine (Finset.sum_eq_zero fun γ _ => ?_).trans (by simp)
      have z : M (l 0) (γ 0) α = 0 := by rw [hM, hF]; exact if_neg fun h => by cases h
      rw [z]; simp
    | some δ =>
      have ih := sum_run hM β T n (Fin.tail l) (Fin.tail u) (u 0) δ (fun w => Φ fun t => if u 0 ≤ t then w t else α) hu'
      have r : tra F ((u 0, l 0) :: List.ofFn fun k => (u k.succ, l k.succ)) α = fun t => if u 0 ≤ t then tra F (List.ofFn fun k => (u k.succ, l k.succ)) δ t else α := by
        funext t; rw [tra, hF]; rfl
      rw [r]
      show _ = Complex.exp _ * m (l 0) α * gz F m A (List.ofFn fun k => (u k.succ, l k.succ)) (u 0) δ T β * _
      rw [mul_assoc]
      refine Eq.trans ?_ (congrArg (fun z => Complex.exp (-(((u 0 - t0) * A α : ℝ) : ℂ)) * m (l 0) α * z) ih)
      dsimp only; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hM, hF]
      by_cases h0 : γ 0 = δ
      · rw [if_pos (congrArg some h0.symm)]
        by_cases h1 : γ (Fin.last n) = β
        · rw [if_pos h1, if_pos ⟨h0, h1⟩]; ring
        · rw [if_neg h1, if_neg fun q => h1 q.2, mul_zero]
      · rw [if_neg (fun q : some δ = some (γ 0) => h0 (Option.some.inj q).symm), if_neg (fun q : γ 0 = δ ∧ γ (Fin.last n) = β => h0 q.1)]; simp
variable {X T E : Type} [Fintype X] [Fintype T] [Fintype E]
/-- probed factors of a list, along a state path -/
def prJ (w0 : It → ℂ) (c : ℝ → It → E → ℂ) (N : X → K → ℝ) (r : T → ℝ) (L : List (ℝ × It)) (w : ℝ → K) : Jet (Coord T X E) :=
  (L.map fun p => eventJ (w0 p.2) (c p.1 p.2) 0).prod * FH.C86Z.weight (exposure fun t x => (N x (w (r t)) : ℂ)) 0
theorem word_run {M : It → Matrix K K ℂ} (hM : ∀ x γ α, M x γ α = if F x α = some γ then m x α else 0) (β : ℝ) (w0 : It → ℂ) (c : ℝ → It → E → ℂ) (N : X → K → ℝ) (r : T → ℝ)
    {n : ℕ} (l : Fin n → It) {u : Fin n → ℝ} (hu : StrictMono u) (s) :
    (∑ γ : Fin (n+1) → K, if γ 0 = γ (Fin.last n) then wordF β A M w0 c N r l u γ s else 0) =
      ∑ α, gz F m A (List.ofFn fun k => (u k, l k)) 0 α β α * prJ w0 c N r (List.ofFn fun k => (u k, l k)) (tra F (List.ofFn fun k => (u k, l k)) α) s := by
  have h := fun α => sum_run A hM α β n l u 0 α (fun w => prJ w0 c N r (List.ofFn fun k => (u k, l k)) w s) hu
  rw [← Finset.sum_congr rfl fun α _ => h α, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e : wordF β A M w0 c N r l u γ s = wmg A 0 β M l u γ * prJ w0 c N r (List.ofFn fun k => (u k, l k)) (fun t => γ (cnt u t)) s := by
    unfold wordF prJ; rw [Jet.base_mul, List.map_ofFn, List.prod_ofFn]; rfl
  by_cases q : γ 0 = γ (Fin.last n)
  · rw [if_pos q, Finset.sum_eq_single (γ 0) (fun α _ h => if_neg fun k => h k.1.symm) (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, q.symm⟩, e]
  · rw [if_neg q]; exact (Finset.sum_eq_zero fun α _ => if_neg fun k => q (k.1.trans k.2.symm)).symm
end
end FH.W16
#print axioms FH.W16.word_run
