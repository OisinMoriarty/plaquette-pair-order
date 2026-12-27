/-
  The discarded reserves up to radius 2R fit into a set of volume bounded by R times total seam area.
-/
import FH.SH_PSlabHit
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

def Zones (Fl : List Flag) (A : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ U : Set V3, volume U ≤ er (A*R) ∧
    ∀ F ∈ Fl, F.r ≤ 2*R → Q3 F.x (16*F.r) ⊆ U

def packC (P : Params) : ℝ := 1228800 + 2 * P.K

theorem packC_nn (P : Params) : 0 ≤ packC P := by unfold packC; positivity

theorem discard_zones (D : Dv I B Q S) (hk : 1 ≤ P.K) (hu : 0 < u)
    (hB : ∀ i ∈ I, Block (B i) u) (hf : FlagsOk P r₀ s Q Fl) (hr : 1 ≤ r₀) :
    Zones (lost P u I B Fl) (packC P * (Q.vol/u)) := by
  classical
  intro R hR
  have hp : 0 ≤ R := by linarith
  have k1 : 1 ≤ (P.K:ℝ) := by exact_mod_cast hk
  have hk' : 0 < (P.K:ℝ) := zero_lt_one.trans_le k1
  have v := volume_nn Q
  by_cases h : 2*R*P.K ≤ u
  · refine ⟨⋃ i ∈ I, ⋃ f, slab (B i) u R f,?_,?_⟩
    · refine (vol_all D hu hp (fun i hi => (hB i hi).lg)).trans (ENNReal.ofReal_le_ofReal ?_)
      have he : 1228800 ≤ packC P := le_add_of_nonneg_right (by positivity)
      rw [mul_right_comm (packC P)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hp) (div_nonneg v hu.le)
    intro F hF hF'
    obtain ⟨hF,hn⟩ := List.mem_filter.mp hF
    have nr := hr.trans (hf.scale F hF).1
    obtain ⟨i,hi,z,hz,hz'⟩ := touches D nr (hf.inside F hF)
    have hrk : F.r*P.K ≤ u := (mul_le_mul_of_nonneg_right hF' hk'.le).trans h
    have hru := (le_mul_of_one_le_right (zero_le_one.trans nr) k1).trans hrk
    have hn' : ¬(B i).deep F.x (16*F.r) := fun h =>
      of_decide_eq_true hn ⟨i,hi,(le_div_iff₀ hk').mpr hrk,h⟩
    exact (slab_cover (hB i hi) nr hru hF' hz hz' hn').trans
      (Set.subset_iUnion₂ (s:=fun i _ => ⋃ f, slab (B i) u R f) i hi)
  · refine ⟨Q.set,?_,fun F hF _ => hf.inside F (List.mem_of_mem_filter hF)⟩
    have vol : volume Q.set = er Q.vol := FH.BR.boxSet_vol Q
    rw [vol]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : u ≤ packC P * R := by unfold packC; linarith
    calc Q.vol = u * (Q.vol/u) := (mul_div_cancel₀ _ hu.ne').symm
      _ ≤ packC P * R * (Q.vol/u) := mul_le_mul_of_nonneg_right a (div_nonneg v hu.le)
      _ = _ := mul_right_comm _ _ _

#print axioms discard_zones
end FH.QG.SH.MF
