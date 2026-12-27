import FH.CT_Frame
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Frame
open Function

lemma sum_edit {A : Matrix Loc Loc ℂ} {x : S} {s : S → Loc}
    {f : (S → Loc) → ℂ} (hf : ∀ p, emb x A s p = 0 → f p = 0) :
    ∑ p, f p = ∑ z, f (update s x z) := by
  have i : Injective (update s x) := fun u v h => by simpa using congrFun h x
  rw [← Finset.sum_image i.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro p _ hn
  apply hf
  rw [emb_entry,if_neg]
  exact fun h => hn <| Finset.mem_image.2 ⟨p x,Finset.mem_univ _,by
    ext y
    by_cases e : y = x
    · subst y; simp
    · rw [update_of_ne e, h y e]⟩

lemma emb_edit (A : Matrix Loc Loc ℂ) (x : S) (s : S → Loc) (z : Loc) :
    emb x A s (update s x z) = A (s x) z ∧ emb x A (update s x z) s = A z (s x) := by
  rw [emb_entry,emb_entry,if_pos (fun y h => (update_of_ne h _ _).symm),
    if_pos (fun y h => update_of_ne h _ _),update_self]
  exact ⟨rfl,rfl⟩

lemma edit_left (R : Matrix (S → Loc) (T → Loc) ℂ)
    (A : Matrix Loc Loc ℂ) (x : S) (s : S → Loc) (t : T → Loc) :
    (emb x A * R) s t = ∑ z, A (s x) z * R (update s x z) t := by
  rw [mul_apply, sum_edit (A:=A) (x:=x) (s:=s) (hf:=by intro p h; rw [h, zero_mul])]
  simp_rw [fun z => (emb_edit A x s z).1]

lemma edit_right (R : Matrix (S → Loc) (T → Loc) ℂ)
    (A : Matrix Loc Loc ℂ) (y : T) (s : S → Loc) (t : T → Loc) :
    (R * emb y A) s t = ∑ z, R s (update t y z) * A z (t y) := by
  rw [mul_apply, sum_edit (A:=Aᴴ) (x:=y) (s:=t) (hf:=by
    intro p h
    rw [← emb_star,conjTranspose_apply] at h
    rw [show emb y A p t = 0 from star_eq_zero.1 h,mul_zero])]
  simp_rw [fun z => (emb_edit A y t z).2]

lemma vac_edit {x : S} {X : Finset S} (hx : x ∈ X) (s : S → Loc) (z : Loc) :
    vac D X (update s x z) = vac D X s := by
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [update_of_ne (show y ≠ x from fun h => Finset.mem_compl.1 hy (h.symm ▸ hx))]

end Frame

#print axioms Frame.edit_right
end FH.CT
