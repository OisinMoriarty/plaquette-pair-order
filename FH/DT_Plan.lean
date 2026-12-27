/-
Choice of the dyadic stopping rule, including the exceptional repeated-wrap case. The same geometric and quadratic constants work for all prism sizes, colors, phases and dimensions.
-/
import FH.DT_PrismTilt
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

def exceptions (m L : ℕ) (t : ℝ) :=
  walls m ∪ (time m L t '' (↑(Finset.range L) : Set ℕ))

theorem tree_div (hm : 2 ≤ m) (j : ℕ) (t : ℝ) (q : Prism i) (c : Colors i) :
    Dv (tree m L j t q c) Pad.box (FHG.tbox m m) (exceptions m L t) :=
  divide hm _ _ ((Set.Finite.image _ (Finset.finite_toSet _)).union
    (Set.Finite.image _ (Finset.finite_toSet _))) Set.subset_union_left

theorem clear_cuts (a : ∀ y ∈ h.2, y.1 ∉ exceptions m L t) : Clear m L t h := by
  intro y hy j hj e
  exact a y hy (Or.inr ⟨j,Finset.mem_range.2 hj,e.symm⟩)

def areaW (m L j : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i) (σ : ℝ) :=
  weightCost Pad.box (tree m L j t q c) σ

theorem area_zero (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i) (σ : ℝ) :
    areaW m L 0 t q c σ = (m:ℝ)^3 := by
  let G := stable m L t q c
  have e : tier m 0 0 G = space m := Finset.filter_true_of_mem fun _ _ => Nat.eq_zero_of_le_zero level_le
  change weightCost Pad.box (leaves m 0 G) σ = _
  rw [tier_sum,Finset.sum_range_one,e,card_space]
  simp [density]

theorem area_nn (m L j : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i) (σ : ℝ) :
    0 ≤ areaW m L j t q c σ := by
  unfold areaW weightCost
  exact Finset.sum_nonneg fun p _ => by rw [Pad.width]; positivity

def netK (σ : ℝ) := 512*225*Net.geom σ

theorem plan (hσ : 0 < P.σ) (lo : 8 ≤ i) (hi : i ≤ Nat.log 2 m)
    (b : Frame m L i t (dt m L)) (hα : ∀ z, |α z| ≤ 1) (q : Prism i) :
    ∃ j, (j = 0 ∨ Tame q c α) ∧
      areaW m L j t q c P.σ ≤ netK P.σ * Net.fee P m i + repeatK * quad i α := by
  by_cases u : Tame q c α
  · refine ⟨i,Or.inr u,?_⟩
    refine (fee_net (stable_sparse hi b q c) (by norm_num) lo hσ hi).trans ?_
    exact le_add_of_nonneg_right (by unfold quad repeatK; positivity)
  · refine ⟨0,Or.inl rfl,?_⟩
    rw [area_zero]
    refine (repeat_cost (spatial_frame hi) b hα u).trans (le_add_of_nonneg_left ?_)
    have p := Net.geom_one hσ
    have r := Net.fee_pos (m:=m) hσ i
    unfold netK
    positivity

def expense (τ H e : ℝ) := 2000 + 7*tariff τ 500 H + e
def cvol (τ H e σ : ℝ) := 208 + expense τ H e * netK σ
def kvol (τ H q e : ℝ) := expense τ H e * repeatK + q*geoK

theorem price (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m)
    (b : Frame m L i t (dt m L)) {H qv e : ℝ} (a : 0 ≤ qv) (d : 0 ≤ e)
    (u : areaW m L j t q c P.σ ≤ netK P.σ * Net.fee P m i + repeatK * quad i α) :
    2000*areaW m L j t q c P.σ +
      (P.p*(m:ℝ)^3 + 104*(m:ℝ)^2 +
        ((7*tariff P.τ 500 H + e)*areaW m L j t q c P.σ +
          qv*energy Pad.box (tree m L j t q c) (tilt q c t α))) ≤
    P.p*(m:ℝ)^3 + cvol P.τ H e P.σ * Net.fee P m i + kvol P.τ H qv e * quad i α := by
  have v := mul_le_mul_of_nonneg_left (tilt_energy (spatial_frame hi) b j q c α) a
  have r := tariff_nn P 500 H
  have p := mul_le_mul_of_nonneg_left u (show 0 ≤ expense P.τ H e by unfold expense; positivity)
  unfold cvol kvol expense at *
  linarith only [v,p,fee_seam hσ hi]

end Oct
end FH.DT
#print axioms FH.DT.Oct.plan
#print axioms FH.DT.Oct.price

