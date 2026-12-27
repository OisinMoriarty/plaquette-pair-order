/-
FH.W15_Mono. Mixed Taylor coefficients (`FH.W14.D`) of a product of functions of the single strengths. No axioms, no `sorry`.
-/
import FH.W14_Tay
set_option linter.unusedVariables false
noncomputable section
namespace FH.W15
open Classical FH.C FH.W14

/-- product of functions of one strength each -/
def sep (f : Fin 4 → ℂ → ℂ) (y : Fld) : ℂ := ∏ i, f i (y i)

theorem dd_sep (f : Fin 4 → ℂ → ℂ) (i : Fin 4) : dd i (sep f) = sep (Function.update f i (deriv (f i))) := by
  funext y
  unfold dd sep
  have e : (fun z : ℂ => ∏ j, f j ((y + z • ee i) j)) = fun z => (∏ j ∈ Finset.univ.erase i, f j (y j)) * f i (y i + z) := by
    funext z
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [ee, this]
    · simp [ee]
  rw [e, deriv_const_mul_field, deriv_comp_const_add, add_zero, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Function.update_self]

theorem op_sep (f : Fin 4 → ℂ → ℂ) (i : Fin 4) (s : Finset (Fin 4)) :
    op i s (sep f) = sep (Function.update f i (if i ∈ s then deriv (f i) else f i)) := by
  unfold op
  split_ifs with h
  · exact dd_sep f i
  · rw [Function.update_eq_self]

theorem D_sep (f : Fin 4 → ℂ → ℂ) (s : Finset (Fin 4)) (y : Fld) :
    D s (sep f) y = ∏ i, (if i ∈ s then deriv (f i) else f i) (y i) := by
  unfold D
  rw [op_sep, op_sep, op_sep, op_sep]
  unfold sep
  simp only [Fin.prod_univ_four]
  simp

/-- the coefficient of a slot choice -/
def co (y : Fld) : Option (Fin 4) → ℂ
  | none => 1
  | some k => y k

/-- `D s` at 0 of a monomial: 1 if every slot of `s`, and no other, occurs, exactly once -/
theorem D_mono {ι : Type*} [Fintype ι] (q : ι → Option (Fin 4)) (s : Finset (Fin 4)) :
    D s (fun y => ∏ p, co y (q p)) 0 =
      if ∀ k, (Finset.univ.filter fun p => q p = some k).card = if k ∈ s then 1 else 0 then 1 else 0 := by
  have e : (fun y : Fld => ∏ p, co y (q p)) = sep fun k z => z ^ (Finset.univ.filter fun p => q p = some k).card := by
    funext y
    unfold sep
    have h : ∀ p, co y (q p) = ∏ k, if q p = some k then y k else 1 := fun p => by
      cases h : q p with
      | none => simp [co]
      | some a => simp [co]
    simp_rw [h]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [e, D_sep]
  have h : ∀ k : Fin 4, (if k ∈ s then deriv (fun z : ℂ => z ^ (Finset.univ.filter fun p => q p = some k).card) else fun z : ℂ => z ^ (Finset.univ.filter fun p => q p = some k).card) ((0:Fld) k) =
      if (Finset.univ.filter fun p => q p = some k).card = (if k ∈ s then 1 else 0) then 1 else 0 := fun k => by
    generalize (Finset.univ.filter fun p => q p = some k).card = m
    by_cases hk : k ∈ s
    · simp only [hk, if_true, Pi.zero_apply]
      rcases m with _ | _ | m
      · simp
      · simp
      · simp
    · simp only [hk, if_false, Pi.zero_apply]
      rcases m with _ | m <;> simp
  simp_rw [h]
  rw [Finset.prod_ite_zero]
  simp
#print axioms D_mono
end FH.W15
