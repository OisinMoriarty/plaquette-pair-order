import FH.CT_Emb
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
variable {a : Frame S T} {x : S}

lemma swap_chk (hx : x ∈ a.X) (s : S → Loc) (t : T → Loc) :
    a.chk (update s x (t (a.u x))) t ↔ a.chk s (update t (a.u x) (s x)) := by
  constructor
  · intro h y hy
    by_cases e : y = x
    · subst y; rw [update_self]
    · have e' : a.u y ≠ a.u x := fun hh => e (a.inj hy hx hh)
      simpa [update_of_ne e,update_of_ne e'] using h y hy
  · intro h y hy
    by_cases e : y = x
    · subst y; rw [update_self]
    · have e' : a.u y ≠ a.u x := fun hh => e (a.inj hy hx hh)
      simpa [update_of_ne e,update_of_ne e'] using h y hy

lemma slot (hx : x ∈ a.X) (A : Matrix Loc Loc ℂ) :
    emb x A * a.R D = a.R D * emb (a.u x) A := by
  classical
  ext s t
  rw [edit_left,edit_right]
  rw [Finset.sum_eq_single_of_mem (t (a.u x)) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem (s x) (Finset.mem_univ _)]
  · rw [mul_comm]; congr 1
    unfold R
    rw [vac_edit hx, vac_edit (a.forth _ hx)]
    exact if_congr (swap_chk hx s t) rfl rfl
  · intro p _ hp
    have e : ¬a.chk s (update t (a.u x) p) := fun h => hp (by simpa using (h x hx).symm)
    rw [R,if_neg e,zero_mul]
  · intro p _ hp
    have e : ¬a.chk (update s x p) t := fun h => hp (by simpa using h x hx)
    rw [R,if_neg e,mul_zero]

lemma emb_it (hx : x ∈ a.X) (A : Matrix Loc Loc ℂ) :
    IT (a.R D) (emb x A) (emb (a.u x) A) :=
  ⟨slot hx A,by rw [emb_star,emb_star,slot hx]⟩
end Frame

#print axioms Frame.emb_it
end FH.CT
