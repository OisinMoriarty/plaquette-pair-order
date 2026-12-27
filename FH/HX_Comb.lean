/-
FH.HX_Comb: commuting local channels applied at many places (steps 1 and 4 of Lemma I.15), as one operator inequality `comb`.
-/
import FH.HX_I14

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
section
variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
/-- `∑_b K_b† A K_b` -/
def Kr (K : Bool → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ := ∑ b, (K b)ᴴ * A * K b
/-- `∑_b s_b K_b† A K_b`, `s = ±1` -/
def Ks (K : Bool → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ := ∑ b : Bool, (if b then (1:ℂ) else -1) • ((K b)ᴴ * A * K b)
lemma Kr_add (K : Bool → Matrix n n ℂ) (A B : Matrix n n ℂ) : Kr K (A + B) = Kr K A + Kr K B := by unfold Kr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [mul_add, add_mul]
lemma Kr_sub (K : Bool → Matrix n n ℂ) (A B : Matrix n n ℂ) : Kr K (A - B) = Kr K A - Kr K B := by unfold Kr; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [mul_sub, sub_mul]
lemma Kr_sum {κ : Type*} (K : Bool → Matrix n n ℂ) (s : Finset κ) (F : κ → Matrix n n ℂ) : Kr K (∑ i ∈ s, F i) = ∑ i ∈ s, Kr K (F i) := by
  unfold Kr; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum, Finset.sum_mul]
lemma Kr_fix {K : Bool → Matrix n n ℂ} (h1 : ∑ b, (K b)ᴴ * K b = 1) {A : Matrix n n ℂ} (hA : ∀ b, A * K b = K b * A) : Kr K A = A := by
  unfold Kr; rw [Finset.sum_congr rfl fun b _ => show (K b)ᴴ * A * K b = (K b)ᴴ * K b * A by rw [mul_assoc, hA, mul_assoc], ← Finset.sum_mul, h1, one_mul]
/-- **the comb**: `H - ∑ s_j A_j ≥ e` for all signs gives `H + ∑_j (Φ_j H - H - Ψ_j A_j) ≥ e`. -/
theorem comb (H : Matrix n n ℂ) (K : ι → Bool → Matrix n n ℂ) (A : ι → Matrix n n ℂ) (e : ℝ) (J : Finset ι)
    (h1 : ∀ j ∈ J, ∑ b, (K j b)ᴴ * K j b = 1)
    (cA : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b, A j * K i b = K i b * A j)
    (cC : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ b, (Kr (K j) H - H - Ks (K j) (A j)) * K i b = K i b * (Kr (K j) H - H - Ks (K j) (A j)))
    (low : ∀ s : ι → Bool, ∀ v : Vec n, e * ‖v‖^2 ≤ (ev v (H - ∑ j ∈ J, (if s j then (1:ℂ) else -1) • A j)).re) :
    ∀ v : Vec n, e * ‖v‖^2 ≤ (ev v (H + ∑ j ∈ J, (Kr (K j) H - H - Ks (K j) (A j)))).re := by
  have key : ∀ I : Finset ι, I ⊆ J → ∀ s : ι → Bool, ∀ v : Vec n,
      e * ‖v‖^2 ≤ (ev v (H + ∑ j ∈ I, (Kr (K j) H - H - Ks (K j) (A j)) - ∑ j ∈ J \ I, (if s j then (1:ℂ) else -1) • A j)).re := by
    intro I
    induction I using Finset.induction with
    | empty => intro _ s v; simpa using low s v
    | insert i I hi ih =>
      intro hI s v
      have hiJ : i ∈ J := hI (Finset.mem_insert_self _ _)
      have hIJ : I ⊆ J := (Finset.subset_insert _ _).trans hI
      set C := fun j => Kr (K j) H - H - Ks (K j) (A j) with hC
      set R := ∑ j ∈ J \ insert i I, (if s j then (1:ℂ) else -1) • A j with hR
      have hJ : J \ I = insert i (J \ insert i I) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
        · rintro ⟨a, b⟩; by_cases hx : x = i; · exact Or.inl hx
          · exact Or.inr ⟨a, by tauto⟩
        · rintro (rfl | ⟨a, b⟩); · exact ⟨hiJ, hi⟩
          · exact ⟨a, by tauto⟩
      have ih' : ∀ (b : Bool) (w : Vec n), e * ‖w‖^2 ≤ (ev w (H + ∑ j ∈ I, C j - R - (if b then (1:ℂ) else -1) • A i)).re := fun b w => by
        have := ih hIJ (Function.update s i b) w
        rw [hJ, Finset.sum_insert (by simp)] at this
        have e2 : ∑ j ∈ J \ insert i I, (if Function.update s i b j then (1:ℂ) else -1) • A j = R := Finset.sum_congr rfl fun j hj => by
          have : j ≠ i := fun h => by rw [h] at hj; simp at hj
          rw [Function.update_of_ne this]
        rw [e2, Function.update_self] at this
        rwa [show H + ∑ j ∈ I, C j - R - (if b then (1:ℂ) else -1) • A i = H + ∑ j ∈ I, C j - ((if b then (1:ℂ) else -1) • A i + R) by abel]
      have g1 : Kr (K i) (H + ∑ j ∈ I, C j - R) = Kr (K i) H + ∑ j ∈ I, C j - R := by
        rw [Kr_sub, Kr_add, Kr_sum, Finset.sum_congr rfl fun j hj => Kr_fix (h1 i hiJ) (cC i hiJ j (hIJ hj) fun h => hi (h ▸ hj))]
        congr 1
        refine Kr_fix (h1 i hiJ) fun b => ?_
        rw [hR, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_sdiff.mp hj
        rw [smul_mul_assoc, mul_smul_comm, cA i hiJ j hj'.1 (fun h => hj'.2 (h ▸ Finset.mem_insert_self _ _))]
      have g2 : H + ∑ j ∈ insert i I, C j - R = ∑ b, (K i b)ᴴ * (H + ∑ j ∈ I, C j - R - (if b then (1:ℂ) else -1) • A i) * K i b := by
        have : ∑ b, (K i b)ᴴ * (H + ∑ j ∈ I, C j - R - (if b then (1:ℂ) else -1) • A i) * K i b = Kr (K i) (H + ∑ j ∈ I, C j - R) - Ks (K i) (A i) := by
          unfold Kr Ks; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_sub ((K i b)ᴴ), sub_mul, mul_smul_comm, smul_mul_assoc]
        rw [this, g1, Finset.sum_insert hi]; show _ + (Kr (K i) H - H - Ks (K i) (A i) + _) - _ = _; abel
      have nrm : ∑ b, ‖act (K i b) v‖^2 = ‖v‖^2 := by
        have : ev v (∑ b, (K i b)ᴴ * K i b) = ev v 1 := by rw [h1 i hiJ]
        have h2 := congrArg Complex.re this
        rw [ev_one, Complex.ofReal_re, Fintype.sum_bool, ev_add, Complex.add_re, ev_self, ev_self] at h2; rw [Fintype.sum_bool]; exact h2
      rw [g2, Fintype.sum_bool, ev_add, Complex.add_re, ← nrm, Fintype.sum_bool, mul_add]
      have s1 : ∀ (M K' : Matrix n n ℂ), ev v (K'ᴴ * M * K') = ev (act K' v) M := fun M K' => by
        unfold ev; rw [mul_assoc, act_mul, act_mul, ← inner_act_left (A := K')]
      rw [s1, s1]; exact add_le_add (ih' true _) (ih' false _)
  intro v
  have := key J (Finset.Subset.refl _) (fun _ => true) v
  simpa using this
#print axioms comb
end
end FH.HX
