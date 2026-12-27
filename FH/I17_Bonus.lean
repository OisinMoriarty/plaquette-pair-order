/- The positive part of the volume reward after paying for the observed events. -/
import FH.I17_Season
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.Gauge
variable {r u C L₁ L₂ : ℝ}
open FH.QG.SH.MF.Tr
variable {p M : ℝ} {fl : FreeList} {t : Boxes ι} {μ : Mean}

def count (Q : Box) (fl : FreeList) := number (region Q) (lst fl.2.1 fl.2.2)

def earn (Y : Fixd) (Q : Box) (fl : FreeList) :=
  Y.pst / 16 * Q.vol - penalty Y Y.pst * count Q fl

def bonus (Y : Fixd) (Q : Box) (fl : FreeList) := max 0 (earn Y Q fl)

def collect (Y : Fixd) (I : Finset ι) (B : ι → Box) (fl : FreeList) :=
  ∑ i ∈ I, bonus Y (B i) fl

theorem number_sum (A : Set V3) (fl : FreeList) :
    number A (lst fl.2.1 fl.2.2) = ∑ i, hit A (fl.2.1 i, fl.2.2 i) := by
  simp only [number,lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem count_meas (Q : Box) : RealFM (count Q) := by
  intro n ev
  simp only [count,number,lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  exact Finset.measurable_fun_sum Finset.univ (fun i _ => (hit_meas (region_meas Q) (ev i)).comp
    (measurable_pi_apply i))

theorem earn_meas (Y : Fixd) (Q : Box) : RealFM (earn Y Q) :=
  fun _ _ => measurable_const.sub (measurable_const.mul (count_meas Q _ _))

theorem bonus_meas (Y : Fixd) (Q : Box) : RealFM (bonus Y Q) :=
  fun _ _ => measurable_const.max (earn_meas Y Q _ _)

theorem collect_meas (Y : Fixd) (I : Finset ι) (B : ι → Box) :
    RealFM (collect Y I B) :=
  fun _ _ => Finset.measurable_fun_sum _ fun _ _ => bonus_meas _ _ _ _

theorem hit_sum (t : Boxes ι) (e : Ev) :
    hit (cover t) e = ∑ i ∈ t.I, hit (region (t.R i)) e := by
  by_cases a : point e ∈ cover t
  · obtain ⟨i,hi,hp⟩ := cover_iff.mp a
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hit,a,hp]
    intro j hj hn
    have k := Set.disjoint_left.mp (t.sep hi hj hn.symm) hp
    exact if_neg k
  rw [show hit (cover t) e = 0 from if_neg a]
  exact (Finset.sum_eq_zero fun i hi => if_neg (show point e ∉ region (t.R i) from
    fun h => a (cover_iff.mpr ⟨i,hi,h⟩))).symm

theorem count_sum (t : Boxes ι) (fl : FreeList) :
    number (cover t) (lst fl.2.1 fl.2.2) = ∑ i ∈ t.I, count (t.R i) fl := by
  simp only [count,number_sum,hit_sum t]
  rw [Finset.sum_comm]

theorem earn_test (Y : Fixd) (t : Boxes ι) (fl : FreeList)
    (h : ∀ i ∈ t.I, region (t.R i) ⊆ region Q) :
    test Y Y.pst t Q fl =
      ∑ i ∈ t.I, earn Y (t.R i) fl + ∑ i ∈ t.I, Y.pst/16 * (t.R i).vol := by
  rw [test,cover_vol t h,count_sum]
  simp only [earn,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

#print axioms earn_test
#print axioms collect_meas
end FH.I17
