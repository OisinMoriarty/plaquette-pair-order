import FH.CT_Basic
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
namespace Route

variable {s t : FHG.Shape} {a : Frame s.V t.V}
    {R : Matrix (s.V → Loc) (t.V → Loc) ℂ} {b : SBas D}
    {p : (s.V → Loc) × (s.V → Loc)} {q : (t.V → Loc) × (t.V → Loc)}
    {α β : s.V → b.Λ} {α' β' : t.V → b.Λ}

variable {r : Route s t} (hD : D.Good) (h : Lift r.fr (ord s) (ord t) R)
include hD h

variable (ε : ℝ) (hor : Bool)

theorem phi_c {e : Bd s} (hs : Xe s e ⊆ r.fr.X) :
  IT (R ⊗ₖ R) (Lt.mat D ε hor (.inr (.inr (.inl e))))
    (Lt.mat D ε hor (.inr (.inr (.inl (r.link e))))) := by
  have p := h.QX hD hs
  rw [← r.Xe_img hs] at p
  simp only [Lt.mat,tw2]
  exact ((p.mul (ph (D:=D) h hs)).mul p).two.smul _

theorem exch_c {e : Bd s} (hs : Xe s e ⊆ r.fr.X) (dir : Bool) :
  IT (R ⊗ₖ R) (Lt.mat D ε hor (.inr (.inr (.inr (.inl (e,dir))))))
    (Lt.mat D ε hor (.inr (.inr (.inr (.inl (r.link e,dir)))))) := by
  have p := h.PX hD hs
  rw [← r.Xe_img hs] at p
  have E := exch hD h hs
  simp only [Lt.mat]
  cases dir <;> simp only [if_true, Bool.false_eq_true, if_false]
  · exact ((E.star.left.mul (IT.one.sub p.right)).add (E.star.right.mul (IT.one.sub p.left))).smul _
  · exact ((E.left.mul (IT.one.sub p.right)).add (E.right.mul (IT.one.sub p.left))).smul _

theorem cr_c {e : Bd s} (hs : Xe s e ⊆ r.fr.X) (dir : Bool) :
  IT (R ⊗ₖ R) (Lt.mat D ε hor (.inr (.inr (.inr (.inr (.inl (e,dir)))))))
    (Lt.mat D ε hor (.inr (.inr (.inr (.inr (.inl (r.link e,dir))))))) := by
  have p := QQ hD h hs
  rw [← r.Xe_img hs] at p
  have m := crossing hD h (hs <| Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (hs <| Finset.mem_insert_self _ _)
  simp only [Lt.mat,r.axis,r.start,r.finish e hs]
  split
  · split
    · exact (p.mul m).mul p
    · exact (p.mul m.star.neg).mul p
  · exact IT.zero

theorem pin_c {x : s.V} (hx : x ∈ r.fr.X) (dir : Bool) :
  IT (R ⊗ₖ R) (Lt.mat D ε hor (.inr (.inr (.inr (.inr (.inr (.inl (x,dir))))))))
    (Lt.mat D ε hor (.inr (.inr (.inr (.inr (.inr (.inl (r.fr.u x,dir)))))))) := by
  have p := QQ hD h (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.image_singleton] at p
  have m := bF hD h hx
  simp only [Lt.mat,tw2]
  split
  · exact (p.mul m.star.two).mul p
  · exact (p.mul m.two).mul p
end Route

#print axioms Route.phi_c
#print axioms Route.cr_c
end FH.CT
