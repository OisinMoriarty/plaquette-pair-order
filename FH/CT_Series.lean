import FH.CT_Layer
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

theorem ser1_c {a : At s} {l : List (At s)} {k : List (At s × At s)}
    (hs : (ser1 D s a l k).1 ⊆ r.fr.X) :
    Carries r R (ser1 D s a l k) (ser1 D t (r.atH a) (l.map r.atH) (k.map r.pair)) := by
  obtain ⟨ha,hl,hk⟩ := ser1_in.1 hs
  have w := Wh_c (D:=D) h ha
  have init : Carries r R
      (XA s a, Wh D s a - ((l.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a))
      (XA t (r.atH a), Wh D t (r.atH a) - ((l.length + 1 : ℕ) : ℂ)⁻¹ •
        D.offX (XA t (r.atH a)) (Wh D t (r.atH a))) :=
    ⟨ha,r.XA_img ha,w.op.sub ((w.off hD h).smul _)⟩
  have c := nst_c hD h init hl hk
  simp only [ser1,List.length_map]
  exact ⟨c.sub,c.img,c.op.smul _⟩

theorem ser2_c {p : At s × At s} {k : List (At s × At s)}
    (hs : (ser2 D s p k).1 ⊆ r.fr.X) :
    Carries r R (ser2 D s p k) (ser2 D t (r.pair p) (k.map r.pair)) := by
  obtain ⟨hp,hk⟩ := ser2_in.1 hs
  have w := A2_c hD h hp
  let A := A2h D s p.1 p.2
  let B := A2h D t (r.atH p.1) (r.atH p.2)
  have init : Carries r R (A.1,D.offX A.1 A.2) (B.1,D.offX B.1 B.2) :=
    ⟨w.sub,w.img,w.off hD h⟩
  have c := nst_c hD h init (l:=[]) (by simp) hk
  simp only [ser2,List.length_map,pair]
  exact ⟨c.sub,c.img,c.op.smul _⟩

theorem q_sand {A : As s} {B : As t} (g : Carries r R A B) :
    IT R (D.QX A.1 * A.2 * D.QX A.1) (D.QX B.1 * B.2 * D.QX B.1) := by
  rw [g.img]
  have p := h.QX hD g.sub
  exact (p.mul g.op).mul p

end Route

#print axioms Route.ser1_c
#print axioms Route.ser2_c
end FH.CT
