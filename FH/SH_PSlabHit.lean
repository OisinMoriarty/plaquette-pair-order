/-
  Each discarded small flag lies over a face of the selected child. The entire reserve is covered, even on a seam.
-/
import FH.SH_PSlab
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}
open FH.F8

private theorem side {a b z x y r : ℝ} (hz : a ≤ z) (hz' : z ≤ b) (hb : b-a ≤ 2*u)
    (hx : |z-x| ≤ 1) (hy : |y-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ u) :
    y ∈ spanI a (20*u) := by
  rw [abs_le] at hx hy
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  exact ⟨by linarith,by linarith⟩

private theorem around {a b z x y w r : ℝ} (hz : a ≤ z) (hz' : z ≤ b)
    (hx : |z-x| ≤ 1) (hy : |y-x| ≤ 16*r) (hw : |w-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ 2*R) :
    (w < a → y ∈ spanI a (64*R)) ∧ (b < w → y ∈ spanI b (64*R)) := by
  rw [abs_le] at hx hy hw
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem slab_cover (hb : Block Q u) (hr : 1 ≤ F.r) (hru : F.r ≤ u) (hrR : F.r ≤ 2*R)
    {z : V3} (hz : z ∈ Q.set) (hz' : z ∈ Q3 F.x 1)
    (hn : ¬Q.deep F.x (16*F.r)) :
    Q3 F.x (16*F.r) ⊆ ⋃ f, slab Q u R f := by
  intro y hy
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hn
  obtain ⟨a,b,d₁,d₂,t,t'⟩ := hz
  have i : x1 Q - x0 Q ≤ 2*u := by unfold x1 x0;linarith [hb.up.1]
  have j : y1 Q - y0 Q ≤ 2*u := by unfold y1 y0;linarith [hb.up.2.1]
  have k : Q.t1 - Q.t0 ≤ 2*u := by unfold Box.t1;linarith [hb.up.2.2]
  have sx := side a b i hz'.1 hy.1 hr hru
  have sy := side d₁ d₂ j hz'.2.1 hy.2.1 hr hru
  have st := side t t' k hz'.2.2 hy.2.2 hr hru
  have ex := around a b hz'.1 hy.1 hw.1 hr hrR
  have ey := around d₁ d₂ hz'.2.1 hy.2.1 hw.2.1 hr hrR
  have et := around t t' hz'.2.2 hy.2.2 hw.2.2 hr hrR
  by_cases h1 : w.1 < x0 Q
  · exact Set.mem_iUnion.mpr ⟨.x1lo,ex.1 h1,sy,st⟩
  by_cases h2 : x1 Q < w.1
  · exact Set.mem_iUnion.mpr ⟨.x1hi,ex.2 h2,sy,st⟩
  by_cases h3 : w.2.1 < y0 Q
  · exact Set.mem_iUnion.mpr ⟨.x2lo,sx,ey.1 h3,st⟩
  by_cases h4 : y1 Q < w.2.1
  · exact Set.mem_iUnion.mpr ⟨.x2hi,sx,ey.2 h4,st⟩
  by_cases h5 : w.2.2 < Q.t0
  · exact Set.mem_iUnion.mpr ⟨.tlo,sx,sy,et.1 h5⟩
  by_cases h6 : Q.t1 < w.2.2
  · exact Set.mem_iUnion.mpr ⟨.thi,sx,sy,et.2 h6⟩
  exact (hn ⟨le_of_not_gt h1,le_of_not_gt h2,le_of_not_gt h3,le_of_not_gt h4,
    le_of_not_gt h5,le_of_not_gt h6⟩).elim

#print axioms slab_cover
end FH.QG.SH.MF
