import FH.CT_Support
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


theorem bF {x : s.V} (hx : x ∈ r.fr.X) : IT R (D.bF x) (D.bF (r.fr.u x)) :=
  h.emb x hx _ (ev_kb hD false true)

omit hD in
theorem charge {x : s.V} (hx : x ∈ r.fr.X) : IT R (qq x) (qq (r.fr.u x)) :=
  h.emb x hx _ (ev_diag _)

theorem QQ {X : Finset s.V} (hs : X ⊆ r.fr.X) :
    IT (R ⊗ₖ R) (QQ' D s X) (QQ' D t (X.image r.fr.u)) :=
  IT.one.sub ((h.PX hD hs).left.mul (h.PX hD hs).right)

theorem crossing {x y : s.V} (hx : x ∈ r.fr.X) (hy : y ∈ r.fr.X) :
    IT (R ⊗ₖ R) (Cxy D x y) (Cxy D (r.fr.u x) (r.fr.u y)) :=
  let u := bF hD h hx
  let v := bF hD h hy
  (u.left.star.mul v.right).add (u.right.star.mul v.left)

theorem exch {b : Bd s} (hs : Xe s b ⊆ r.fr.X) :
    IT R ((D.bF (bsn b))ᴴ * D.bF (bfs b)) ((D.bF (bsn (r.link b)))ᴴ * D.bF (bfs (r.link b))) := by
  rw [r.start,r.finish b hs]
  exact (bF hD h (hs <| Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).star.mul
    (bF hD h (hs <| Finset.mem_insert_self _ _))

omit hD in
theorem ph {b : Bd s} (hs : Xe s b ⊆ r.fr.X) :
    IT R ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs b) + qq (bsn b)))
      ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs (r.link b)) + qq (bsn (r.link b)))) := by
  rw [r.start,r.finish b hs]
  exact (IT.one.smul _).add (((charge h (hs <| Finset.mem_insert_self _ _)).add
    (charge h (hs <| Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).smul _)
end Route

#print axioms Route.crossing
#print axioms Route.exch
end FH.CT
