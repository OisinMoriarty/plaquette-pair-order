/-
Center the core by an even spatial and integer temporal translation. Both sides of each exterior bond have room for a spare neighbour.
-/
import FH.RS16_Gaps
import FH.KQ_Shift
import FH.GR_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

abbrev grid (d : ℕ) := (FHG.tbox d 1).sites
def outside (Q : Box) (d : ℕ) := grid d \ Q.sites

structure Frame (Q : Box) (d : ℕ) : Prop where
  width : d = Q.L1 + 512
  square : Q.L1 = Q.L2
  cube : Q.len = (Q.L1 : ℝ)
  t : Q.t0 = 1/2
  x₁ : 2 ≤ Q.x1 ∧ Q.x1 + Q.L1 + 2 ≤ d
  x₂ : 2 ≤ Q.x2 ∧ Q.x2 + Q.L2 + 2 ≤ d

theorem Frame.hd (f : Frame Q d) : 2 ≤ d := by have := f.width;omega
theorem Frame.hi (f : Frame Q d) : 1 ≤ (d:ℝ) - Q.t1 := by
  rw [Box.t1,f.t,f.cube,f.width];push_cast;linarith

theorem mem_sites : x ∈ Q.sites ↔
    (Q.x1 ≤ x.1 ∧ x.1 < Q.x1 + Q.L1) ∧ (Q.x2 ≤ x.2 ∧ x.2 < Q.x2 + Q.L2) := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
theorem mem_grid : x ∈ grid d ↔ (0 ≤ x.1 ∧ x.1 < d) ∧ (0 ≤ x.2 ∧ x.2 < d) := by
  simp [grid,FHG.tbox,Box.sites]

theorem grid_card (d : ℕ) : (grid d).card = d^2 := by
  simp [grid,FHG.tbox,Box.sites,pow_two]

theorem grid_root (hd : 2 ≤ d) : rooted (grid d) := by
  refine ⟨mem_grid.mpr (by simp;omega),?_⟩
  intro x hx ne
  rw [mem_grid] at hx
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun hz => ne (Prod.ext h hz)
    refine ⟨(x.1,x.2-1),mem_grid.mpr ?_,?_,?_⟩ <;>
      simp only [adj,height] <;> omega
  refine ⟨(x.1-1,x.2),mem_grid.mpr ?_,?_,?_⟩ <;>
    simp only [adj,height] <;> omega

theorem Frame.sub (f : Frame Q d) : Q.sites ⊆ grid d := by
  intro x hx
  rw [mem_grid];rw [mem_sites] at hx
  have := f.x₁;have := f.x₂;omega

theorem Frame.spare (f : Frame Q d) (hx : x ∈ Q.sites) (hy : y ∉ Q.sites)
    (a : adj x y) : y ∈ outside Q d ∧ ∃ z ∈ outside Q d, adj y z := by
  have := f.x₁;have := f.x₂
  rw [mem_sites] at hx hy
  unfold adj at a
  refine ⟨Finset.mem_sdiff.mpr ⟨mem_grid.mpr (by omega),mt mem_sites.mp hy⟩,
          (2*y.1-x.1,2*y.2-x.2),?_⟩
  rw [outside,Finset.mem_sdiff,mem_grid,mem_sites,adj]
  omega

theorem recenter (hc : Q.IsCube) (hl : (Q.L1:ℝ) = Q.s) (ht : ∃ j : ℤ, Q.t0 = j + 1/2)
    (hd : d = Q.L1 + 2*1*b₀) :
    ∃ (o : Site) (j : ℤ) (U : Box), Even o.1 ∧ Even o.2 ∧ KQ.Tr o j Q U ∧ Frame U d := by
  obtain ⟨m,hm⟩ := ht
  let o : Site := (2*(1-Q.x1/2),2*(1-Q.x2/2))
  let U : Box := {Q with x1 := Q.x1 + o.1, x2 := Q.x2 + o.2, t0 := 1/2}
  have sq := hc.2.1
  change d = Q.L1 + 512 at hd
  refine ⟨o,-m,U,even_two_mul _,even_two_mul _,⟨rfl,rfl,rfl,rfl,?_,rfl⟩,
    hd,sq,hc.2.2.2.trans hl.symm,rfl,?_,?_⟩
  · change (1:ℝ)/2 = Q.t0 + (-m:ℤ)
    rw [hm,Int.cast_neg];ring
  · simp only [U,o]; omega
  simp only [U,o];omega

#print axioms recenter
#print axioms Frame.spare
end FH.RS16
