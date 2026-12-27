/-
Each routed link admits one lift of a single original edge. Across a seam the endpoints may use different period representatives.
-/
import FH.CY_GNode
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

def readsPoint (p : MkB d J) (a : Site × ℝ) :=
  redT d a.1 = (point p).site ∧ ∃ k : ℤ, a.2 = (point p).time + k * J

def ReadsEdge (p q : MkB d J) (e : (Site × ℝ) × (Site × ℝ)) :=
  FHG.EdgeKind e.1 e.2 ∧ readsPoint p e.1 ∧ readsPoint q e.2

theorem base_red (x : Pl d) : redT d (base x) = base x := FH.R4.bx_red (dom_mem x)

theorem side {b : Bool} [NeZero d] (h : tp d (nbr (base x) b) = y) :
    ∃ a c, adjacent a c ∧ redT d a = base x ∧ redT d c = base y := by
  refine ⟨base x,nbr (base x) b,?_,base_red _,?_⟩
  · cases b <;> simp [adjacent,nbr]
  · exact (tp_red.mp (h.trans (tp_val _).symm)).trans (base_red _)

theorem along [NeZero d] (h : nbS d x y) :
    ∃ a c, adjacent a c ∧ redT d a = base x ∧ redT d c = base y := by
  have rev {a c : Site} (he : adjacent a c) : adjacent c a := by unfold adjacent at *;omega
  rcases h with he|he|he|he
  · exact side (b:=true) he
  · obtain ⟨a,c,ha,hb,hc⟩ := side (x:=y) (b:=true) he
    exact ⟨c,a,rev ha,hc,hb⟩
  · exact side (b:=false) he
  · obtain ⟨a,c,ha,hb,hc⟩ := side (x:=y) (b:=false) he
    exact ⟨c,a,rev ha,hc,hb⟩

theorem tickShift (J : ℕ) [NeZero J] (i : ℤ) :
    ∃ k : ℤ, (i:ℝ) = ((tj J i).val:ℝ) + k * J := by
  obtain ⟨k,hk⟩ := emod_lift J i
  change (((tj J i).val):ℝ) = _ at hk
  exact ⟨-k,by rw [hk];push_cast;ring⟩

variable [NeZero d] [NeZero J]
theorem line (h : Link d J p q) : ∃ e, ReadsEdge p q e := by
  cases h with
  | spoke x t a b s χ =>
    refine ⟨((base x,lvl χ t.1),(base x,t.1)),.inr (.inr ⟨rfl,.inl ?_⟩),
      ⟨base_red x,?_⟩,base_red x,0,?_⟩
    · cases χ <;> simp [lvl]
    · change ∃ k : ℤ, (lvl χ t.1:ℝ) = _ + k * J
      simp only [point,FHG.Node.time,Int.cast_natCast]
      exact tickShift _ _
    · simp [point,FHG.Node.time]
  | cross x y j hh =>
    obtain ⟨a,c,ha,hb,hc⟩ := along hh
    exact ⟨((a,j.val),(c,j.val)),.inl ⟨ha,rfl,j.val,by simp⟩,
      ⟨hb,0,by simp [point,FHG.Node.time]⟩,hc,0,by simp [point,FHG.Node.time]⟩
  | rise x j =>
    refine ⟨((base x,j.val),(base x,(j.val:ℝ)+1)),.inr (.inl ⟨rfl,j.val,.inl ⟨by simp,by simp⟩⟩),
      ⟨base_red x,0,by simp [point,FHG.Node.time]⟩,base_red x,?_⟩
    have a := tickShift J ((j:ℕ)+1)
    push_cast at a
    simpa [point,FHG.Node.time] using a

#print axioms line
end FH.CY.GT
