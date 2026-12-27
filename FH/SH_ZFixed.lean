/-
  Fixed families and sparse families of disjoint rectangles as two applications of the simultaneous estimate.
-/
import FH.SH_ZLimit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}
variable {I : Finset ι} {N : ℕ} {A C V R₀ L W U q ε τ : ℝ} {f g : FreeList → ℝ≥0∞}

namespace Board
variable (D : Board ι)
variable {H : Observer} {μ : Mean} {i : Fin 3}

def work (H : Observer) (i : Fin 3) (fl : FreeList) :=
  ∑ j ∈ D.I, gain (D.V j) (H.J i (D.R j) fl)

theorem fixed (h : H.Tests μ i A C L w) (he : Strong A ε)
    (hl : 0 ≤ L) (hn : 0 < N) (hd : D.valid D.I)
    (hk : 0 ≤ K)
    (hc : ∀ j ∈ D.I, D.V j/(N:ℝ)^2 + C * wide (D.R j) w^2 + (2*N + 1) ≤ K) :
    μ.E (fun fl => er (D.work H i fl)) ≤ er ((L + D.I.card*(K+1) + 1)/(ε/2)) := by
  refine (D.estimate h he hl hn (2*N+1) (D.work H i)
    (show 0 ≤ (D.I.card:ℝ)*K by positivity) (half_pos he.pos) ?_).trans ?_
  · intro fl _
    refine ⟨D.I,hd,?_⟩
    rw [work,Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    unfold value
    linarith only [hc j hj]
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith only [D.fee_each N]) (half_pos he.pos).le)

theorem fee_global (N : ℕ) {q : ℝ} (hk : D.I.card * (2*(N:ℝ)+1) ≤ Real.exp q) :
    fee (D.all N) q ≤ 1 := by
  rw [fee,all,Finset.card_product,angles_card,Real.exp_neg,←div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  push_cast
  exact hk

theorem selected (h : H.Tests μ i A C L w) (he : Strong A ε)
    (hl : 0 ≤ L) (hn : 0 < N) (hq : D.I.card * (2*(N:ℝ)+1) ≤ Real.exp q)
    (y : FreeList → ℝ) (hu : 0 < U)
    (hy : ∀ fl, μ.live fl → ∃ S, D.valid S ∧
      (∀ j ∈ S, D.V j/(N:ℝ)^2 + C * wide (D.R j) w^2 + q ≤
        ε/4 * gain (D.V j) (H.J i (D.R j) fl)) ∧
      U*y fl ≤ ∑ j ∈ S, gain (D.V j) (H.J i (D.R j) fl)) :
    μ.E (fun fl => er (y fl)) ≤ er ((L + 2)/(ε/4*U)) := by
  have h₀ := he.pos
  refine (D.estimate h he hl hn q y (le_refl 0) (show 0 < ε/4*U by positivity) ?_).trans ?_
  · intro fl hf
    obtain ⟨S,hs,hc,hy'⟩ := hy fl hf
    refine ⟨S,hs,?_⟩
    rw [zero_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ ε/4)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    unfold value
    linarith only [hc j hj]
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith only [D.fee_global N hq]) (by positivity))

end Board

#print axioms Board.fixed
#print axioms Board.selected
end FH.QG.SH.MF
