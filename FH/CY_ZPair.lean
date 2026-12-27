/-
The sign intertwiner for a translated term on two fermion layers.
-/
import FH.CY_ZOp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {s : FHG.Shape} {e : s.V ≃ s.V}
    {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {r : Route s s}
    {A B : M2 s} {l : Lt s} {α β : s.V → b.Λ}
    {p u : (s.V → Loc) × (s.V → Loc)}

def double (e : s.V ≃ s.V) :=
  Equiv.prodCongr (relocate e (T:=Loc)) (relocate e (T:=Loc))

def joint (e : s.V ≃ s.V) (p : (s.V → Loc) × (s.V → Loc)) :=
  spatialSign (ord s) e p.1 + spatialSign (ord s) e p.2

def supportSign (b : SBas D) (e : s.V ≃ s.V) (α : s.V → b.Λ) :=
  inversions (ord s) e (b.par ∘ α)

def fermion (e : s.V ≃ s.V) := signMat (relocate e (T:=Loc)) (spatialSign (ord s) e)

theorem make_lift (he : r.fr.u = e) : Lift r.fr (ord s) (ord s) (fermion e) := by
  constructor
  · intro x _ y _ i j
    rw [he]
    exact (cOp_cross (ord_inj s) e x i).inter.star.mul (cOp_cross (ord_inj s) e y j).inter
  · intro x _ O hO
    rw [he]
    exact (even_cross (ord s) e x hO).inter

theorem double_sign (e : s.V ≃ s.V) :
    fermion e ⊗ₖ fermion e = signMat (double e) (joint e) := by
  ext p u : 1
  change fermion e p.1 u.1 * fermion e p.2 u.2 = _
  unfold fermion signMat joint double
  simp only [z_add,Equiv.prodCongr_apply,Prod.ext_iff]
  by_cases h₁ : relocate e p.1 = u.1 <;> by_cases h₂ : relocate e p.2 = u.2 <;>
    simp [h₁,h₂]

theorem translate_matrix (hD : D.Good) (he : r.fr.u = e) (hl : l.X D ⊆ r.fr.X)
    (ε : ℝ) (hor : Bool) :
    (r.letM l).X D = (l.X D).image e ∧
    Crosses (double e) (joint e) (l.mat D ε hor) ((r.letM l).mat D ε hor) := by
  obtain ⟨hx,h⟩ := Route.matrix hD (make_lift he) ε hor hl
  rw [he] at hx
  rw [double_sign] at h
  exact ⟨hx,crosses_of_it h⟩

#print axioms translate_matrix
end FH.CY.GT
