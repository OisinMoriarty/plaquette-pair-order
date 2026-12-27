/-
Use the same graph on the inner cover in all the subboxes of a slab.
The only additional edge datum read by these kernels is the full-edge
charge.
-/
import FH.P84R_Chosen
import FH.An_Inner
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG.Anchor (Inner)
variable {P : Params} {L J ℓ b j : ℕ} {ρ δ s c C₂ μ₀ : ℝ}
    {R : List FHG.Flag} {G : FHG.Graph} {w : World}

theorem Grid.jge {k : ℕ} (p : Grid L J k s ρ) : L ≤ J := by
  calc
    L = 1*L := (one_mul _).symm
    _ ≤ J/L*L := Nat.mul_le_mul_right _ p.times
    _ = J := p.cyc

namespace Pick
variable (p : Pick P L J ℓ ρ R)

theorem inner_time (h : j < J/L) (a : 0 < δ) (d : δ < 1) :
    -(J:ℝ) ≤ (p.board δ j).slab.t0 ∧ (p.board δ j).slab.t1 ≤ 2*(J:ℝ) := by
  have u : -(L:ℝ) < p.A.2.2 := by exact_mod_cast p.inside.2.2.1
  have v : (p.A.2.2:ℝ)+1 ≤ L := by
    exact_mod_cast (by have := p.inside.2.2.2;omega : p.A.2.2+1 ≤ (L:ℤ))
  have t : (L:ℝ) ≤ J := by exact_mod_cast p.grid.jge
  have y : j*(L:ℝ)+L ≤ J := by
    exact_mod_cast (by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right L h).trans_eq p.grid.cyc : j*L+L ≤ J)
  change -(J:ℝ) ≤ p.A.2.2+δ+j*(L:ℝ) ∧ p.A.2.2+δ+j*(L:ℝ)+L ≤ 2*(J:ℝ)
  constructor <;> linarith [show 0 ≤ j*(L:ℝ) by positivity]

theorem inner (h : j < J/L) (a : 0 < δ) (d : δ < 1) :
    Inner L J (p.board δ j).slab := by
  intro x k
  obtain ⟨u,v⟩ := HX.Cu.mem_s.mp k.1
  obtain ⟨t,q⟩ := p.inner_time h a d
  change p.A.1 ≤ x.site.1 ∧ x.site.1 < p.A.1+L at u
  change p.A.2.1 ≤ x.site.2 ∧ x.site.2 < p.A.2.1+L at v
  have y := p.inside.1
  have z := p.inside.2.1
  exact ⟨by omega,by omega,t.trans k.2.1.le,k.2.2.trans_le q⟩

theorem inner_piece (h : j < J/L) (a : 0 < δ) (d : δ < 1)
    (i : Index) (m : i ∈ pieces L ℓ) : Inner L J ((p.board δ j).piece i) := by
  intro x k
  obtain ⟨u,v,w⟩ := (p.board δ j).division.sub i m
  exact p.inner h a d x ⟨u k.1,v.trans_lt k.2.1,k.2.2.trans_le w⟩

theorem chart (h : j < J/L) (a : 0 < δ) (d : δ < 1)
    (g : ∀ Q, Inner L J Q → FHGR.U.GraphOk Q G)
    (q : ∀ i, w.Λ ≤ (G.edge i).charge) : (p.board δ j).Chart w G :=
  ⟨(g _ (p.inner h a d)).toGraphOk,fun i m => g _ (p.inner_piece h a d i (solid_subset _ _ m)),q⟩

end Pick
#print axioms Pick.inner
#print axioms Pick.inner_piece
#print axioms Pick.chart
end FH.P84R
