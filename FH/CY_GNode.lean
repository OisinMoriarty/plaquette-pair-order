/-
Read each primitive vertex in the fundamental period. The two components of its demand are unchanged.
-/
import FH.Charts_Graph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

def point : MkB d J → FHG.Node
  | .ps x j => .station (base x) j.val
  | .un x t a b s => .phys (base x) t.1 a b s none
  | .ed .. => .station 0 0

theorem point_dom (hm : Live m) :
    (point m).site ∈ (tbox d 1).sites ∧ 0 ≤ (point m).time ∧ (point m).time < J := by
  cases m with
  | un x u _ _ _ => exact ⟨dom_mem x,u.2.1.le,u.2.2⟩
  | ps x j =>
    refine ⟨dom_mem x,?_,?_⟩ <;> simp [point,FHG.Node.time]
  | ed => contradiction

theorem point_src (m : MkB d J) : (point m).src = m.src := by cases m <;> rfl

theorem point_demand (m : MkB d J) :
    demand m = ((point m).dn - (point m).src,(point m).dpar) := by
  cases m <;> rfl

theorem point_uncut (m : MkB d J) (a : Site) (t : ℝ) (b b' : Letter) (s j : ℤ) :
    point m ≠ .phys a t b b' s (some j) := by cases m <;> simp [point]

theorem base_inj : Function.Injective (base (d:=d)) := by
  intro x y e
  simp [FH.RiskH.Charts.base] at e
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)

variable [NeZero d] [NeZero J]
theorem point_distinct (h : Diagram G) (hp : p ∈ G) (hq : q ∈ G)
    (pu : (point p).isPhys = true) (qu : (point q).isPhys = true)
    (hx : (point p).site = (point q).site)
    (ht : (point p).time = (point q).time) : p = q := by
  cases p <;> try contradiction
  cases q <;> try contradiction
  obtain rfl := base_inj hx
  obtain rfl := Subtype.ext ht
  exact h.unique _ _ _ _ _ _ _ _ hp hq

#print axioms point_distinct
end FH.CY.GT
