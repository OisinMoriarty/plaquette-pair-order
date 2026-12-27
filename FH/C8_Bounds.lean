/-
Common constants for the two fixed-wall estimates and conversion from cell records to the boundary of the discrete flow graph.
-/
import FH.C8_Displaced
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (diff)
variable {G : Type} [AddCommGroup G] {e : Letter → G}
open FH.QG.SH.B (plane side)
variable {F : Fin 3 → N3 → G} {z : Fin 3}
variable {M ε δ A : ℝ}
variable {N : Fin 3 → N3 → ℤ} {Np : Fin 3 → N3 → ZMod 2}

def margin (k : ℕ) (ω ε : ℝ) := traceAmp k * Real.sqrt ω + 2 * ε

structure Bounds (P : Params) (c : DConst) (Q V : Box) (k : ℕ)
    (l : Face → ℝ) (a ω : ℝ) (v : V3_D) (ε M A : ℝ) : Prop where
  pos : 0 < a
  o : 0 ≤ ω
  o1 : ω ≤ 1
  e : 0 < ε
  lclose : ∀ f, |l f - a * f.dot v| ≤ ε * a
  amp : traceAmp k * a ≤ 1
  vbound : Real.sqrt (V3_D.sq v) ≤ M
  tilt : ∀ f, 32 * |l f| ≤ A
  small : A * (2*P.B)^2 ≤ 1
  edge : rimErr (lastLevel P.B Q.s) c.k₀ P.B (size V k) ≤ ε * a * size V k^2
  round : 1 ≤ ε * a * size V k^2
  budget : (ε + M + 72 * ((2:ℝ)^k)^2 * margin k ω ε) * a ≤ A

def bg (P : Params) (W : Box) (z : Fin 3) := if z = 2 then P.ν * W.sites.card else 0

def Bound (P : Params) (Q V : Box) (k : ℕ) (A : ℝ) (F : Fin 3 → N3 → ℤ) :=
  ∀ u ∈ skin (2^k), ∀ f : Face,
    |(F (axis f) (plane u f) : ℝ) - bg P (cell Q V k u) (axis f)| ≤ A * size V k^2

structure Tables (P : Params) (Q V : Box) (k : ℕ) (r : Record) (w : ℝ → Word) (A : ℝ)
    (N : Fin 3 → N3 → ℤ) (Np : Fin 3 → N3 → ZMod 2) : Prop where
  bound : Bound P Q V k A N
  fixed : ∀ z u, ¬ free (2^k) z u → N z u = table Letter.n Q V k r w z u
  fixedp : ∀ z u, ¬ free (2^k) z u → Np z u = table Letter.par Q V k r w z u
  net : ∀ u ∈ skin (2^k), ofl N u = 0
  par : ∀ u ∈ skin (2^k), ofl Np u = 0

theorem incident_plane (hu : u ∈ skin (2^k)) (f : Face) :
    incident (2^k) (axis f) (plane u f) := by
  unfold plane
  split
  · exact Or.inr ⟨_,hu,rfl⟩
  · exact Or.inl hu

theorem incident_face (h : incident (2^k) z u) :
    ∃ y ∈ skin (2^k), ∃ f, z = axis f ∧ u = plane y f := by
  rcases h with hu|⟨y,hy,rfl⟩
  · exact ⟨u,hu,fl z,by simp⟩
  · exact ⟨y,hy,fh z,by simp⟩

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g

variable (bnd : Bounds P c Q V k l a ω v ε M A)
include bnd

theorem fixed_bound (hw : Ends Q C lam d W₀) (z : Fin 3) (y : N3)
    (hi : incident (2^k) z y) (hn : ¬ free (2^k) z y) :
    |((table Letter.n Q V k rr W₀ z y : ℤ) : ℝ) - model P Q V k a v z y| ≤
      margin k ω ε * a * size V k^2 := by
  obtain ⟨u,hu,f,rfl,rfl⟩ := incident_face hi
  rw [g.table_error hu]
  have ht := traceAmp_pos k
  have hp := bnd.pos
  have he := bnd.e
  rcases which_face g.enough hu f with h|h|h
  · refine (g.outside_error hu hw h (bnd.lclose f) bnd.edge).trans ?_
    unfold margin
    gcongr;exact le_add_of_nonneg_left (by positivity)
  · refine (g.inner_error hu h hw hp.le bnd.o bnd.o1 bnd.amp).trans ?_
    unfold margin
    gcongr;exact le_add_of_nonneg_right (by positivity)
  · exact (hn h).elim

end Scene
end FH.C8
#print axioms FH.C8.Scene.fixed_bound

