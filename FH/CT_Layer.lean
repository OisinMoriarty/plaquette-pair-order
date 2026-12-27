import FH.CT_Support
import FH.CT_Inside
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

omit hD in
theorem Wh_c {a : At s} (g : XA s a ⊆ r.fr.X) :
    Carries r R (XA s a, Wh D s a) (XA t (r.atH a), Wh D t (r.atH a)) := by
  refine ⟨g,r.XA_img g,?_⟩
  unfold Wh
  apply IT.neg
  refine IT.sum fun i _ => IT.sum fun j _ => ?_
  apply IT.smul
  have m := h.hop _ (g <| Finset.mem_insert_self _ _) _
    (g <| Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (i,a.2.1) (j,a.2.1)
  dsimp only [atH]
  rw [r.start,r.finish _ g]
  split
  · exact m
  · exact m.star

theorem SA_c {a : At s} (g : XA s a ⊆ r.fr.X) :
    Carries r R (XA s a, SA D s a) (XA t (r.atH a), SA D t (r.atH a)) := by
  unfold SA
  have aux := (Wh_c (D:=D) h g).SX hD h
  dsimp only at aux
  exact ⟨g,r.XA_img g,aux⟩

theorem A2_c {p : At s × At s} (g : XA s p.1 ⊆ r.fr.X ∧ XA s p.2 ⊆ r.fr.X) :
    Carries r R (A2h D s p.1 p.2) (A2h D t (r.atH p.1) (r.atH p.2)) := by
  have l := Wh_c (D:=D) h g.2
  exact (SA_c hD h g.1).bracket ⟨g.2,r.XA_img g.2,l.op.sub ((l.off hD h).smul _)⟩

theorem S2_c {p : At s × At s} (g : XA s p.1 ⊆ r.fr.X ∧ XA s p.2 ⊆ r.fr.X) :
    Carries r R (S2h D s p) (S2h D t (r.pair p)) :=
  let l := A2_c hD h g
  ⟨l.sub,l.img,l.SX hD h⟩

theorem nst_c {A : As s} {B : As t} {l : List (At s)} {k : List (At s × At s)}
    (g : Carries r R A B) (hl : ∀ a ∈ l, XA s a ⊆ r.fr.X)
    (hk : ∀ p ∈ k, XA s p.1 ⊆ r.fr.X ∧ XA s p.2 ⊆ r.fr.X) :
    Carries r R (nst D s A l k) (nst D t B (l.map r.atH) (k.map r.pair)) :=
  Carries.fold r.pair _ _ k
    (Carries.fold r.atH _ _ l g (fun _ ma => SA_c hD h (hl _ ma)))
    (fun _ mp => S2_c hD h (hk _ mp))
end Route

#print axioms Route.nst_c
end FH.CT
