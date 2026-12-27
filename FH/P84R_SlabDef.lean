/-
The slab graph and the slab tests of `Stage.Local`, fixed once for a terminal state.

* `Stage.slabGraph a p δ` is a finite cover graph of `a.G`, all charges `q.Λ`. Every copy of
  an edge whose tail lies in the fundamental chart (one spatial period from the board origin,
  one time period from the first seam) has as its index the name `a.N e` of that edge.
* `slabRec` is the record read from a starting word of the torus and the list of the actions
  of one slab, lifted to the chart by `lf` (one copy only).
* `Stage.slabTest a p δ j` is the test of slab `j`: the charge of the edges which are full in
  the slab, and at a marked slab the conditional probabilities of its packet.

The lateral opening of one marked slab (`MarkStep`) is a statement about these definitions.
(The name FH/P84R_Slab.lean is taken by another file.)
-/
import FH.P84R_LocalStep
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG.Anchor (Inner)
open P84T (Sparse Window relabel realize Tracks Wide)
open FH.P84A (canonicalWord seamAt seamBox TM')
open FH.HX.Cu (Ev)
attribute [local irreducible] FHG.cps
variable {d J ℓ j : ℕ} {q : World} {δ : ℝ} {A : Shift} {x y : V3}

/-! ## Definitions -/

/-- the fundamental chart -/
def chartSet (d J : ℕ) (A : Shift) (δ : ℝ) : Set V3 := {x | Charted d J A δ x}

/-- the free move written in a list of torus actions, its first site lifted to the chart -/
def toEv (d : ℕ) (c : Site) (y : Timed) : Option Ev :=
  match y.us with
  | [u,v] => some (y.t,.move (FH.DT.lf d c u.x) (decide (FHG.redT d v.x = FHG.redT d (nbr u.x true)))
      u.a v.a u.a' v.a')
  | _ => none

/-- the free moves of a slab in the chart; nodes and pins do not appear -/
def slabEv (d : ℕ) (c : Site) (l : List Timed) : List Ev := l.filterMap (toEv d c)

/-- the current word of a slab, read periodically -/
def slabWord (m : PA.KT d) (l : List Timed) (t : ℝ) : Word :=
  fun x => wordAt (canonicalWord m) l t (FHG.redT d x)

/-- the record which a slab history induces on a cube of the chart -/
def slabRec (c : Site) (G : FHG.Graph) (m : PA.KT d) (l : List Timed) (Q : Box) : Record :=
  ⟨slabWord m l Q.t0,slabWord m l Q.t1,
    FH.HX.Cu.hv Q (slabEv d c l) ++ FHG.capsOf P84T.actual Q G⟩

namespace Stage
variable (a : Stage q)

/-- the window with the names of the state in the chart -/
def slabWindow (A : Shift) (δ : ℝ) : Window a.G :=
  if h : Sparse q.L q.J (chartSet q.L q.J A δ) then (realize h a.A a.N).choose else allWindow a.A

/-- the graph used in all slabs -/
def slabGraph (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ) : FHG.Graph :=
  relabel q.Λ (P84T.Cut.localG a.A (a.slabWindow p.A δ))

/-- the test of slab j -/
def slabTest (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ) (j : ℕ)
    (m : PA.KT q.L) (l : List Timed) : ℝ≥0∞ :=
  expW (-(q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ))) *
    if j ∈ p.marks δ then ((a.packet p δ j).map fun e =>
      e.probR q.P ⊤ (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ) m l)).prod else 1
end Stage

/-! ## First properties -/

theorem coord_unique {n : ℕ} {z b : ℝ} {k m : ℤ} (h : b ≤ z+k*n ∧ z+k*n < b+n)
    (h' : b ≤ z+m*n ∧ z+m*n < b+n) : k = m := by
  have n0 : (0:ℝ) < n := by linarith
  have u : ((k-m:ℤ):ℝ)*n < 1*n := by push_cast; linarith
  have v : ((m-k:ℤ):ℝ)*n < 1*n := by push_cast; linarith
  have u' : k-m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right u n0.le
  have v' : m-k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right v n0.le
  omega

theorem chart_sparse (d J : ℕ) (A : Shift) (δ : ℝ) : Sparse d J (chartSet d J A δ) := by
  intro v c k t r
  simp only [chartSet,Charted,FHG.pt,Set.mem_setOf_eq,P84T.image_site,P84T.image_time,P84T.space,
    P84T.clock,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_mul,Int.cast_natCast] at t r
  exact Prod.ext (coord_unique t.1 r.1) (Prod.ext (coord_unique t.2.1 r.2.1)
    (coord_unique t.2.2 r.2.2))

theorem toEv_time {c : Site} {y : Timed} {z : Ev} (h : toEv d c y = some z) : z.1 = y.t := by
  unfold toEv at h
  split at h
  · rw [← Option.some.inj h]
  · contradiction

namespace Stage
variable (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)

theorem slab_window (A : Shift) (δ : ℝ) :
    Wide a.A (a.slabWindow A δ) ∧ Tracks a.A (a.slabWindow A δ) a.N (chartSet q.L q.J A δ) := by
  have s := chart_sparse q.L q.J A δ
  rw [slabWindow,dif_pos s]
  exact (realize s a.A a.N).choose_spec

theorem slab_charge (i) : ((a.slabGraph p δ).edge i).charge = q.Λ := rfl

theorem slab_ok {Q : Box} (h : Inner q.L q.J Q) : FHGR.U.GraphOk Q (a.slabGraph p δ) :=
  relabel_graph (a.A.graph_ok _ ((a.slab_window p.A δ).1.cover h))

theorem slab_marked (h : j ∈ p.marks δ) (m l) : a.slabTest p δ j m l =
    expW (-(q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ))) *
      ((a.packet p δ j).map fun e =>
        e.probR q.P ⊤ (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ) m l)).prod := by
  rw [slabTest,if_pos h]

theorem slab_free (h : j ∉ p.marks δ) (m l) : a.slabTest p δ j m l =
    expW (-(q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ))) := by
  rw [slabTest,if_neg h,mul_one]

theorem slab_one (hΛ : 0 ≤ q.Λ) (j m l) : a.slabTest p δ j m l ≤ 1 := by
  unfold slabTest
  refine mul_le_one' ?_ ?_
  · rw [← expW_zero]
    exact expW_le (by have : 0 ≤ q.Λ*(FHG.nFull (p.board δ j).slab (a.slabGraph p δ):ℝ) := by positivity
                      linarith)
  split
  · induction a.packet p δ j with
    | nil => exact le_rfl
    | cons e _ ih => exact mul_le_one' (flag_le e _ _ _) ih
  · exact le_rfl
end Stage

/-! ## The open statement on one marked slab -/

section Mark
open FHG (Fix3 Par Thr Model prm)
open FHGR.U FHGR.U.W
variable [Item3]

/-- Lateral opening of one marked slab of side L, height L, with cost C L^2. The graph and the
tests are the ones defined above. One offset, which avoids the node times, has to be found; it
may depend on everything but `j`. Terminal states only, no source. -/
def MarkStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    ∀ a : Stage (actual M F { q with ε := ε } μ m b L J), a.state.Terminal → 1 ≤ a.f →
    (∀ v, (a.G.node v).src = 0) → ∀ p : Pick (prm M F { q with ε := ε } μ m) L J (FHGR.ellOf b L)
        (radius b L F.X.P₀.K) a.R,
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Safe a.G δ ∧ ∀ j ∈ p.marks δ,
        a.V p δ (a.slabTest p δ) j (j+1) ≤ expW (C*(L:ℝ)^2) * a.block p δ (a.slabGraph p δ) j
end Mark

#print axioms chart_sparse
#print axioms Stage.slab_window
#print axioms Stage.slab_ok
#print axioms Stage.slab_one
end FH.P84R
