import FH.CT_Bond
import FH.CT_Series
import FH.CT_Return
import FH.CT_Sit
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


theorem matrix (ε : ℝ) (hor : Bool) {l : Lt s} (hl : l.X D ⊆ r.fr.X) :
    (r.letM l).X D = (l.X D).image r.fr.u ∧
    IT (R ⊗ₖ R) (l.mat D ε hor) ((r.letM l).mat D ε hor) := by
  rcases l with a|p|e|p|p|p|p|p
  · have w := Wh_c (D:=D) (a:=a) h hl
    refine ⟨w.img,?_⟩
    simp only [letM,Lt.mat,tw2]
    exact (q_sand hD h w).two.smul _
  · have w := A2_c hD h (p:=p) (Finset.union_subset_iff.1 hl)
    refine ⟨w.img,?_⟩
    simp only [letM,Lt.mat,tw2,pair]
    exact (q_sand hD h w).two.smul _
  · exact ⟨r.Xe_img hl,phi_c hD h ε hor hl⟩
  · exact ⟨r.Xe_img hl,exch_c hD h ε hor hl p.2⟩
  · exact ⟨r.Xe_img hl,cr_c hD h ε hor hl p.2⟩
  · exact ⟨(Finset.image_singleton _ _).symm,
      pin_c hD h ε hor (hl (Finset.mem_singleton_self _)) p.2⟩
  · have w := ser1_c hD h (a:=p.1) (l:=p.2.1) (k:=p.2.2) hl
    refine ⟨w.img,?_⟩
    simp only [letM,Lt.mat,List.length_map,tw2]
    split
    · exact w.op.two.smul _
    · exact IT.zero
  · have w := ser2_c hD h (p:=p.1) (k:=p.2) hl
    refine ⟨w.img,?_⟩
    simp only [letM,Lt.mat,List.length_map,tw2]
    split
    · exact IT.zero
    · exact w.op.two.smul _

omit h in
theorem support (ho : r.fr.Ordered (ord s) (ord t)) {l : Lt s} (hl : l.X D ⊆ r.fr.X) :
    (r.letM l).X D = (l.X D).image r.fr.u := (matrix hD (Lift.ordered hD ho) 0 false hl).1

omit h in
theorem entry (ho : r.fr.Ordered (ord s) (ord t)) {l : Lt s} (hl : l.X D ⊆ r.fr.X)
    (ε : ℝ) (hor : Bool) (ha : Frame.States b r.fr α α') (hb : Frame.States b r.fr β β') :
    sit b s (l.mat D ε hor) β α = sit b t ((r.letM l).mat D ε hor) β' α' :=
  Frame.sit_eq hD ho ha hb (matrix hD (Lift.ordered hD ho) ε hor hl).2
end Route

#print axioms Route.matrix
#print axioms Route.entry
end FH.CT
