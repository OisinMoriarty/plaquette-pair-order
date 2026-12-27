/-
The null-slice choice makes every live primitive regular. Consequently
every pointwise union admitted by Spn has an exact diagram.
-/
import FH.Wire_Diagram
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

variable {P : Params} {κ g : ℝ} {X : Finset (RC d J)}

theorem diagram_all (hD : D.Good) (hs : Spn (famC (F0B b ε P hor d J κ g)) X G) :
    Diagram G := by
  change Spn (F0B b ε P hor d J κ g) X G at hs
  obtain ⟨I,h,hd,rfl⟩ := hs
  refine diagrams ?_ ?_
  · intro p hp
    obtain ⟨w,G',s,y,hy⟩ := (h p hp).2
    have hr : (if cfg b ε hor d J p.1.1 p.2.1 then
        f0 b ε P hor d J κ p.1.1 w.1 p.2.1 y else 0) ≠ 0 := hy
    have hc : cfg b ε hor d J p.1.1 p.2.1 := by
      by_contra ho
      exact hr (if_neg ho)
    rw [if_pos hc] at hr
    let B : Batch b ε hor d J := ⟨p.1.1,p.2.1,(orient p.2).2,hc,fun k e => hr (by
      unfold f0 swF
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e,mul_zero,mul_zero])];simp)⟩
    change Diagram B.G
    exact B.diagram hD fun k n he hf => ((orient_regular p.2 hf) k n he).elim
  · intro p hp q hq hn m hm n h₀ he
    have h₁ := F0B_inside b ε P hor d J κ g p.1 p.2 m hm
    have h₂ := F0B_inside b ε P hor d J κ g q.1 q.2 n h₀
    exact Finset.disjoint_left.mp (hd _ hp _ hq hn) h₁ (by
      change m.cell ∈ SZr d J q.1.1
      rwa [he])
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.diagram_all

