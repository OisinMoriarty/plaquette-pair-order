import FH.CT_Frame
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

/-- A partial embedding of the oriented horizontal and vertical bonds. -/
structure Route (s t : FHG.Shape) where
  fr : Frame s.V t.V
  link : Bd s → Bd t
  axis : ∀ b, (link b).1.2 = b.1.2
  start : ∀ b, bfs (link b) = fr.u (bfs b)
  finish : ∀ b, Xe s b ⊆ fr.X → bsn (link b) = fr.u (bsn b)

namespace Route
variable {s t : FHG.Shape} (r : Route s t)
def atH (a : At s) : At t := (r.link a.1, a.2)
def pair (p : At s × At s) : At t × At t := (r.atH p.1,r.atH p.2)
def letM : Lt s → Lt t
  | .inl a => .inl (r.atH a)
  | .inr (.inl p) => .inr (.inl (r.pair p))
  | .inr (.inr (.inl b)) => .inr (.inr (.inl (r.link b)))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inr (.inl (r.link p.1,p.2))))
  | .inr (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inr (.inr (.inl (r.link p.1,p.2)))))
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .inr (.inr (.inr (.inr (.inr (.inl (r.fr.u p.1,p.2))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (r.atH p.1,p.2.1.map r.atH,p.2.2.map r.pair)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (r.pair p.1,p.2.map r.pair)))))))

theorem Xe_img {b : Bd s} (h : Xe s b ⊆ r.fr.X) :
    Xe t (r.link b) = (Xe s b).image r.fr.u := by
  unfold Xe
  rw [r.start,r.finish b h,Finset.image_insert,Finset.image_singleton]

theorem XA_img {a : At s} (h : XA s a ⊆ r.fr.X) :
    XA t (r.atH a) = (XA s a).image r.fr.u := r.Xe_img h

theorem src (l : Lt s) : (r.letM l).src = l.src := by
  rcases l with a|p|b|p|p|p|p|p <;> rfl

theorem skew (l : Lt s) : (r.letM l).skew = l.skew := by
  rcases l with a|p|b|p|p|p|p|p <;> rfl

theorem deg (l : Lt s) : (r.letM l).deg = l.deg := by
  rcases l with a|p|b|p|p|p|p|p <;> simp [Lt.deg,letM]

theorem hops (l : Lt s) : (r.letM l).hops = l.hops.map r.atH := by
  rcases l with a|p|b|p|p|p|p|p <;>
    simp [Lt.hops,letM,pair,List.map_flatMap,List.flatMap_map]

theorem dsp (hor : Bool) (l : Lt s) : (r.letM l).dsp hor = l.dsp hor := by
  have e := r.hops l
  rcases l with a|p|b|p|p|p|p|p <;>
    simp only [letM,Lt.dsp] <;>
    simp only [letM] at e <;>
    first | (rw [e]; simp [atH,r.axis,dA,Function.comp_def]) | simp [r.axis]

theorem fy (y : FH.C.Fld) (l : Lt s) : (r.letM l).fy y = l.fy y := by
  simp [Lt.fy, r.dsp,r.skew]
end Route

#print axioms Route.fy
end FH.CT
