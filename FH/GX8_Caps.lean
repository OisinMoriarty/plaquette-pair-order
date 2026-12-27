/-
FH.GX8_Caps. The trial cap set is a subset of the explicit integer calendar. The distance can be attained when the logarithm is nonzero.
-/
import FH.GX8_Pairs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

theorem caps (p : 0 < P.K) (d : 0 < Q.s) :
    capList P Q.s Q ⊆ {t | t ∈ slots Q} := by
  rintro t ⟨j,u,i,e,lo,hi,a,b,_,s,f,rfl⟩
  have jb : j ∈ bases Q := by
    apply Finset.mem_Icc.2
    constructor
    · have v : (⌊Q.t0⌋:ℝ)-1 ≤ j := by linarith [Int.floor_le Q.t0]
      exact_mod_cast v
    · have v : (j:ℝ) ≤ ⌈Q.t1⌉+1 := by linarith [Int.le_ceil Q.t1]
      exact_mod_cast v
  have m := ms_mono (lt_of_lt_of_le (by positivity) a) b
  have h (r : Bool) : (j,Ms u,i,r) ∈ calendar Q := by
    simp only [calendar,ticks,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true]
    exact ⟨jb,by omega,by omega⟩
  rcases f with rfl|rfl
  · exact List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (h false),rfl⟩
  · exact List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (h true),rfl⟩

def near (A : Set ℝ) (T x : ℝ) := J18.fee T (Metric.infDist x A)

theorem dist_fee {A : Set ℝ} (a : A ⊆ {t | t ∈ L}) (x y : ℝ)
    (v : near A T x ≠ 0) : near A T x + T ≤ peak 1 y x L := by
  have e : A.Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty.mp k] at v
    simp [near,Metric.infDist_empty,J18.fee,logp] at v
  obtain ⟨t,b,h⟩ := ((List.finite_toSet L).subset a).isCompact.exists_infDist_eq_dist e x
  refine (J18.short v).trans ?_
  rw [h,Real.dist_eq,J18.fee,neg_zero,Real.exp_zero]
  exact from_cap (a b) .. 
#print axioms caps
#print axioms dist_fee
end FH.GX8
