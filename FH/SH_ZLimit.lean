/-
  An adaptive simultaneous energy estimate. All measurable functions used in the proof are fixed finite lists of linear tilts.
-/
import FH.SH_ZBoard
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

theorem Mean.affine (μ : Mean) (y : FreeList → ℝ) (he : 0 < ε) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (h : μ.E (fun fl => er (ε*y fl - K)) ≤ er L) :
    μ.E (fun fl => er (y fl)) ≤ er ((K+L)/ε) := by
  have h₀ : FM (fun _ => er K) := fun _ _ => measurable_const
  refine (μ.mono (g:=fun fl => er ε⁻¹ * (er K + er (ε*y fl - K))) ?_).trans ?_
  · intro fl _
    have heq : y fl = ε⁻¹ * (K + (ε*y fl - K)) := by field_simp;ring
    conv => lhs;rw [heq,ENNReal.ofReal_mul (by positivity : 0 ≤ ε⁻¹)]
    exact mul_le_mul_left' ENNReal.ofReal_add_le _
  · rw [μ.smul,μ.add h₀,μ.const,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hk hl]
    exact mul_le_mul_left' (add_le_add le_rfl h) _

namespace Board
variable (D : Board ι)
variable {H : Observer} {μ : Mean} {i : Fin 3}

theorem packed (h : H.Tests μ i A C L w) (he : Strong A ε)
    (hl : 0 ≤ L) (hn : 0 < N) (q : ℝ) (y : FreeList → ℝ)
    (hy : ∀ fl, μ.live fl → ∃ S, D.valid S ∧ y fl ≤ ∑ j ∈ S, D.value H i C w ε q N j fl) :
    μ.E (fun fl => er (y fl)) ≤ er (L + fee (D.all N) q + 1) := by
  classical
  refine μ.pack (D.all N) (D.lists N) (Finset.filter_subset _ _) (D.probe H i A C w ε N)
    ?_ hl (D.trial h he hn) q y ?_
  · intro p n ev
    exact (measurable_const.mul (H.intJ i (D.R p.1) n ev)).sub measurable_const
  · intro fl hf
    obtain ⟨S,hS,hh⟩ := hy fl hf
    obtain ⟨T,hT,hb⟩ := D.choose (H:=H) (i:=i) he hn q C w fl hS
    exact ⟨T,hT,hh.trans hb⟩

theorem estimate (h : H.Tests μ i A C L w) (he : Strong A ε)
    (hl : 0 ≤ L) (hn : 0 < N) (q : ℝ) (y : FreeList → ℝ)
    (hk : 0 ≤ K) (hu : 0 < U)
    (hy : ∀ fl, μ.live fl → ∃ S, D.valid S ∧ U*y fl ≤ K + ∑ j ∈ S, D.value H i C w ε q N j fl) :
    μ.E (fun fl => er (y fl)) ≤ er ((K + (L + fee (D.all N) q + 1))/U) := by
  refine μ.affine y hu hk (add_nonneg (add_nonneg hl (fee_nn _ _)) zero_le_one)
    (D.packed h he hl hn q _ fun fl hf => ?_)
  obtain ⟨S,hS,hh⟩ := hy fl hf
  exact ⟨S,hS,by linarith only [hh]⟩

theorem fee_each (N : ℕ) : fee (D.all N) (2*N + 1) ≤ D.I.card := by
  rw [fee,all,Finset.card_product,angles_card,Real.exp_neg]
  push_cast
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [←div_eq_mul_inv,div_le_one (Real.exp_pos _)]; linarith [Real.add_one_le_exp (2*N+1)])

end Board

#print axioms Board.estimate
#print axioms Board.fee_each
end FH.QG.SH.MF
