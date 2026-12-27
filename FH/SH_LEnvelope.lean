/-
  Replace the arbitrary support-wise choice of slabs by a measurable maximum over finite valid lists.
-/
import FH.SH_LSelect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ}

namespace Thin

variable {D₀ : Board ι}

theorem sup_meas {T : Finset ι} (ht : T.Nonempty) {f : ι → FreeList → ℝ}
    (h : ∀ i ∈ T, RealFM (f i)) : RealFM (fun fl => T.sup' ht (fun i => f i fl)) := by
  intro n ev
  convert Finset.measurable_sup' ht
    (f:=fun i (ts : Fin n → ℝ) => f i ⟨n,ts,ev⟩) (fun i hi => h i hi n ev) using 1
  funext ts
  rw [Finset.sup'_apply]

theorem selected (D₀ : Board ι) (h : H.Tests μ o A C L t) (he : Strong A ε)
    (hl : 0 ≤ L) (hn : 0 < n) (hq : D₀.I.card * (2*(n:ℝ)+1) ≤ Real.exp K)
    (y : FreeList → ℝ) (hu : 0 < U)
    (hy : ∀ fl, μ.live fl → ∃ S, D₀.valid S ∧
      (∀ j ∈ S, D₀.V j/(n:ℝ)^2 + C * wide (D₀.R j) t^2 + K ≤
        ε/4 * gain (D₀.V j) (H.J o (D₀.R j) fl)) ∧
      U*y fl ≤ ∑ j ∈ S, gain (D₀.V j) (H.J o (D₀.R j) fl)) :
    Paid μ y ((L+2)/(ε/4*U)) := by
  classical
  let T := D₀.I.powerset.filter D₀.valid
  have ht : T.Nonempty := ⟨∅,by simp [T,Board.valid]⟩
  let f (S : Finset ι) (fl : FreeList) := ∑ j ∈ S, D₀.value H o C t ε K n j fl
  let z := fun fl => T.sup' ht (fun S => f S fl)
  have hm : RealFM z := by
    refine sup_meas ht (f:=f) ?_
    intro S _ k ev
    unfold f Board.value gain hfun
    refine Finset.measurable_sum _ fun j _ => ?_
    have h₁ := (H.intJ o (D₀.R j) k ev).norm.div_const (D₀.V j)
    have h₂ := (h₁.pow_const 2).min h₁.norm
    simp only [Real.norm_eq_abs] at h₂
    exact (((measurable_const.mul (measurable_const.mul h₂)).sub_const _).sub_const _).sub_const _
  have hz : Paid μ z (L+2) := by
    refine Paid.of_meas hm (by positivity) ((D₀.packed h he hl hn K z ?_).trans ?_)
    · intro fl _
      obtain ⟨S,hs,e⟩ := Finset.exists_mem_eq_sup' ht (fun S => f S fl)
      exact ⟨S,(Finset.mem_filter.mp hs).2,e.le⟩
    exact ENNReal.ofReal_le_ofReal (by linarith [D₀.fee_global n hq])
  have h₀ := he.pos
  rw [div_eq_inv_mul]
  refine (hz.mul (by positivity : 0 ≤ (ε/4*U)⁻¹)).shrink ?_
  intro fl hf
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,mul_assoc]
  obtain ⟨S,hs,hc,hy'⟩ := hy fl hf
  have hS : S ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1,hs⟩
  refine (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ ε/4)).trans ?_
  refine le_trans ?_ (Finset.le_sup' (fun S => f S fl) hS)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by unfold Board.value;linarith only [hc j hj]

end Thin

#print axioms Thin.selected
end FH.QG.SH.MF.Tr
