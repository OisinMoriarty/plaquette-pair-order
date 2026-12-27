import FH.CT_Tensor
import FH.CT_Lift
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Frame

variable {s t : FHG.Shape} {a : Frame s.V t.V}
    {R : Matrix (s.V → Loc) (t.V → Loc) ℂ} {b : SBas D}
    {p : (s.V → Loc) × (s.V → Loc)} {q : (t.V → Loc) × (t.V → Loc)}
    {α β : s.V → b.Λ} {α' β' : t.V → b.Λ}


lemma Um_R (hD : D.Good) (h : a.Ordered (ord s) (ord t)) (ha : States b a α α') (q) :
    (Um b s * (a.R D ⊗ₖ a.R D)) α q = Um b t α' q := by
  rw [mul_apply]
  calc
    _ = ∑ p : (s.V → Loc) × (s.V → Loc), star (Ks t q) *
        (star (∏ x, b.u (α x) (p.1 x,p.2 x)) * (a.R D ⊗ₖ a.R D) p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hn : (a.R D ⊗ₖ a.R D) p q = 0
      · rw [hn,mul_zero,mul_zero,mul_zero]
      rw [Um,phase_eq hD h hn,star_mul',mul_assoc]
    _ = _ := by rw [← Finset.mul_sum,Um,star_mul']; exact congrArg (star (Ks t q) * ·) (vac_sum ha q.1 q.2)

lemma R_Um (hD : D.Good) (h : a.Ordered (ord s) (ord t)) (ha : States b a α α') (p) :
    ((a.R D ⊗ₖ a.R D) * (Um b t)ᴴ) p α' = (Um b s)ᴴ p α := by
  have e := congrArg star (Um_R hD h.rev ha.rev p)
  rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_kronecker,
      flip, rev_rev, ← conjTranspose_apply] at e
  exact e

theorem sit_eq (hD : D.Good) (h : a.Ordered (ord s) (ord t))
    (ha : States b a α α') (hb : States b a β β') {M : M2 s} {N : M2 t}
    (hm : IT (a.R D ⊗ₖ a.R D) M N) : sit b s M β α = sit b t N β' α' := by
  calc
    _ = (Um b s * M * ((a.R D ⊗ₖ a.R D) * (Um b t)ᴴ)) β α' := by
      rw [sit,mul_apply,mul_apply]; simp_rw [R_Um hD h ha]
    _ = ((Um b s * (a.R D ⊗ₖ a.R D)) * (N * (Um b t)ᴴ)) β α' := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (Um b s),hm.eq]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [sit,Matrix.mul_assoc (Um b t),mul_apply,mul_apply]; simp_rw [Um_R hD h hb]
end Frame

#print axioms Frame.sit_eq
end FH.CT
