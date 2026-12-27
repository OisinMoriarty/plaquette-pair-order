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
variable {a : Frame S T} {o : S → ℕ} {o' : T → ℕ}

lemma outside {X : Finset S} {s : S → Loc}
    (h : vac D X s ≠ 0) (hD : D.Good) (x : S) (hx : x ∉ X) :
    nocc (s x) = 2 := by
  apply nocc2 hD
  intro e
  exact h <| Finset.prod_eq_zero (Finset.mem_compl.2 hx) (by rw [e,Complex.ofReal_zero])

lemma good {s : S → Loc} {t : T → Loc} (h : a.R D s t ≠ 0) :
    a.chk s t ∧ vac D a.X s ≠ 0 ∧ vac D a.Y t ≠ 0 := by
  unfold R at h
  split at h
  · exact ⟨‹_›,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
  · exact (h rfl).elim

lemma jw (h : vac D a.X s ≠ 0) (hD : D.Good) (o : S → ℕ) (x : S) :
    JW o x s s = ∏ y ∈ a.X, if o y < o x then sgn (nocc (s y)) else 1 := by
  rw [JW,diagonal_apply_eq]
  refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
  intro y _ hy; rw [outside h hD y hy]; split <;> norm_num [sgn]

lemma JW_it (h : a.Ordered o o') (hD : D.Good) {x : S} (hx : x ∈ a.X) :
    IT (a.R D) (JW o x) (JW o' (a.u x)) := by
  suffices e : JW o x * a.R D = a.R D * JW o' (a.u x) from
    ⟨e,by rw [JW_star,JW_star,e]⟩
  ext s t
  have lhs : (JW o x * a.R D) s t = JW o x s s * a.R D s t := by rw [JW,diagonal_mul,diagonal_apply_eq]
  have rhs : (a.R D * JW o' (a.u x)) s t = a.R D s t * JW o' (a.u x) t t := by rw [JW,mul_diagonal,diagonal_apply_eq]
  rw [lhs,rhs,mul_comm]
  by_cases hz : a.R D s t = 0
  · rw [hz,zero_mul,zero_mul]
  obtain ⟨m,g,g'⟩ := good hz
  rw [jw (a:=a) g hD,jw (a:=a.rev) g' hD]
  change _ = _ * ∏ y ∈ a.Y, if o' y < o' (a.u x) then sgn (nocc (t y)) else 1
  rw [a.prod]
  congr 1
  exact Finset.prod_congr rfl fun y hy => by simp only [m y hy, h y hy x hx]
end Frame

#print axioms Frame.JW_it
end FH.CT
