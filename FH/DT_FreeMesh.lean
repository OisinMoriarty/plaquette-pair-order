/-
Split the open parent into dyadic cubes, with the cap chosen on the observation scale independently of the pressure state.
-/
import FH.DT_FreePrice
import FH.DT_Interfaces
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

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}
open Oct Mirror
variable {j : ℕ} {p : Pad} {cμ cp : ℝ}

def clear (m : ℕ) := Oct.clean {(m:ℝ)} {(m:ℝ)} {(m:ℝ)}
def mesh (m j : ℕ) := leaves m j (clear m)

theorem sparse (h : 2^j ≤ m) : Sparse m j (clear m) 225 := by
  haveI : NeZero m := ⟨ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^j) h)⟩
  have c : ({(m:ℝ)} : Finset ℝ).card * 2^j ≤ 25*m := by simp; omega
  exact sparse_of_planes (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _) c c c

theorem cap (h : p ∈ mesh m j) : p.side ≤ 2^j := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (level_le (u:=v) (G:=clear m) (m:=m))

theorem mesh_domain (h : p ∈ mesh m j) : PieceDomain (2^j) p.box := by
  rcases domains h with a|⟨w,h₁,h₂,_⟩
  · exact .inl a
  · refine .inr ⟨w,h₁,h₂,?_⟩
    rw [Pad.width]
    exact_mod_cast cap h

theorem mesh_divide (hm : 2 ≤ m) (τ : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    Dv (mesh m j) Pad.box (FHG.tbox m m) (walls m ∪ blind m τ u l) := by
  have h : (walls m).Finite := (Finset.finite_toSet _).image _
  exact divide hm j (clear m) (h.union (finite_blind ..)) Set.subset_union_left

def scale (σ : ℝ) := 256*225*Net.geom σ

theorem scale_nn (hσ : 0 < σ) : 0 ≤ scale σ := by
  unfold scale
  have h := Net.geom_one hσ
  linarith

theorem mesh_cost (h : 2^j ≤ m) (a : 8 ≤ j) (hσ : 0 < σ) :
    weightCost Pad.box (mesh m j) σ ≤ scale σ * (drift σ ((2:ℕ)^j) * (m:ℝ)^3) := by
  refine (Oct.cost_raw (sparse h) (by norm_num) a hσ).trans ?_
  unfold scale drift
  push_cast
  rw [Real.rpow_sub_one (by positivity)]
  exact le_of_eq (by ring)

theorem mesh_nn : 0 ≤ weightCost Pad.box (mesh m j) σ := by
  apply Finset.sum_nonneg
  intro p _
  rw [Pad.width]
  positivity

def overhead (τ C Cp σ : ℝ) := (|fee τ C 0|+Cp)*scale σ

theorem overhead_nn (hp : 0 ≤ Cp) (hσ : 0 < σ) :
    0 ≤ overhead τ C Cp σ := by
  have := scale_nn hσ
  unfold overhead
  positivity

theorem mesh_fee (h : 2^j ≤ m) (hi : 8 ≤ j) (hσ : 0 < σ) (hp : 0 ≤ Cp) :
    fee τ C (adjust Cp a (drift σ ((2:ℕ)^j))) * weightCost Pad.box (mesh m j) σ ≤
    overhead τ C Cp σ * ((a^2+drift σ ((2:ℕ)^j)) * (m:ℝ)^3) := by
  let r := drift σ ((2:ℕ)^j)
  have hr : 0 < r := drift_pos _ (by positivity)
  have he : 0 ≤ adjust Cp a r := adjust_nn hp a hr.le
  have ht : fee τ C (adjust Cp a r) ≤ |fee τ C 0| + adjust Cp a r := by
    have := le_abs_self (fee τ C 0)
    unfold fee rateC at *
    linarith
  refine (mul_le_mul_of_nonneg_right ht mesh_nn).trans ?_
  refine (mul_le_mul_of_nonneg_left (mesh_cost h hi hσ) (by positivity)).trans ?_
  have hj := scale_nn hσ
  have hw : (|fee τ C 0| + adjust Cp a r) * r ≤ (|fee τ C 0|+Cp) * (a^2+r) := by
    linarith [adjusted Cp a hr, show 0 ≤ |fee τ C 0| * a^2 by positivity]
  unfold overhead
  have hh := mul_le_mul_of_nonneg_right hw (show 0 ≤ scale σ * (m:ℝ)^3 by positivity)
  dsimp [r] at *
  linarith

end Free
end FH.DT
#print axioms FH.DT.Free.mesh_fee

