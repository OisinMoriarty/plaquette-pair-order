/-
  The enlarged face slabs charge a fixed multiple of area times thickness, independent of the cut locations.
-/
import FH.SH_PAssign
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}
open FH.BR FH.F8

def x0 (Q : Box) : ℝ := Q.x1 - 1/2
def x1 (Q : Box) : ℝ := Q.x1 + Q.L1 - 1/2
def y0 (Q : Box) : ℝ := Q.x2 - 1/2
def y1 (Q : Box) : ℝ := Q.x2 + Q.L2 - 1/2
def spanI (x t : ℝ) : Set ℝ := {z | |z-x| ≤ t}

def slab (Q : Box) (u R : ℝ) : Face → Set V3
  | .x1lo => spanI (x0 Q) (64*R) ×ˢ (spanI (y0 Q) (20*u) ×ˢ spanI Q.t0 (20*u))
  | .x1hi => spanI (x1 Q) (64*R) ×ˢ (spanI (y0 Q) (20*u) ×ˢ spanI Q.t0 (20*u))
  | .x2lo => spanI (x0 Q) (20*u) ×ˢ (spanI (y0 Q) (64*R) ×ˢ spanI Q.t0 (20*u))
  | .x2hi => spanI (x0 Q) (20*u) ×ˢ (spanI (y1 Q) (64*R) ×ˢ spanI Q.t0 (20*u))
  | .tlo => spanI (x0 Q) (20*u) ×ˢ (spanI (y0 Q) (20*u) ×ˢ spanI Q.t0 (64*R))
  | .thi => spanI (x0 Q) (20*u) ×ˢ (spanI (y0 Q) (20*u) ×ˢ spanI Q.t1 (64*R))

theorem vol_spanI (x t : ℝ) : volume (spanI x t) = er (2*t) := by
  have he : spanI x t = Set.Icc (x-t) (x+t) := by
    ext z
    simp only [spanI,Set.mem_setOf_eq,Set.mem_Icc,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [he,Real.volume_Icc]
  congr 1
  ring

theorem vol_slab (Q : Box) (hu : 0 ≤ u) (hr : 0 ≤ R) (f : Face) :
    volume (slab Q u R f) = er (204800 * R * u^2) := by
  cases f <;> simp only [slab,vol3,vol_spanI] <;>
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)] <;>
    congr 1 <;> ring

theorem vol_slabs (Q : Box) (hu : 0 ≤ u) (hr : 0 ≤ R) :
    volume (⋃ f, slab Q u R f) ≤ er (1228800 * R * u^2) := by
  refine (measure_iUnion_le _).trans_eq ?_
  rw [tsum_fintype]
  simp only [vol_slab Q hu hr,Finset.sum_const,Finset.card_univ,
    show Fintype.card Face = 6 by decide,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

theorem vol_all (D : Dv I B Q S) (hu : 0 < u) (hr : 0 ≤ R)
    (hb : ∀ i ∈ I, Large (B i) u) :
    volume (⋃ i ∈ I, ⋃ f, slab (B i) u R f) ≤ er (1228800 * R * (Q.vol/u)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => vol_slabs (B i) hu.le hr)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← D.vol,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ hu,sq]
  obtain ⟨a,b,d₁⟩ := hb i hi
  unfold Box.vol
  gcongr

#print axioms vol_all
end FH.QG.SH.MF
