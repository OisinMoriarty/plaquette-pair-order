/-
  A single mean bound for subcollections chosen after observing the history. The tilt tests are fixed in advance.
-/
import FH.SH_ZGain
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

def fee (I : Finset ι) (q : ℝ) := I.card * Real.exp (-q)

theorem fee_nn (I : Finset ι) (q : ℝ) : 0 ≤ fee I q := by unfold fee;positivity

theorem pay_fee (I : Finset ι) (q : ℝ) (S : Finset (Finset ι)) (hs : S ⊆ I.powerset) :
    ∑ T ∈ S, Real.exp ((T.card:ℝ)*(-q) - fee I q) ≤ 1 := by
  have hh : ∑ T ∈ I.powerset, Real.exp ((T.card:ℝ)*(-q)) ≤ Real.exp (fee I q) := by
    rw [fee,Real.exp_nat_mul]
    simp only [Real.exp_nat_mul]
    have e : ∏ _i ∈ I, (1 + Real.exp (-q)) =
        ∑ T ∈ I.powerset, Real.exp (-q)^T.card := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_const]
    rw [← e,Finset.prod_const]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.exp (-q))]) _
  simp only [Real.exp_sub,←Finset.sum_div]
  rw [div_le_one (Real.exp_pos _)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le).trans hh

theorem Mean.pack (μ : Mean) (I : Finset ι) (S : Finset (Finset ι)) (hs : S ⊆ I.powerset)
    (u : ι → FreeList → ℝ) (hm : ∀ i, RealFM (u i))
    (hL : 0 ≤ L)
    (hb : ∀ T ∈ S, μ.E (fun fl => er (Real.exp (∑ i ∈ T, u i fl))) ≤ er (Real.exp L))
    (q : ℝ) (y : FreeList → ℝ)
    (hy : ∀ fl, μ.live fl → ∃ T ∈ S, y fl ≤ ∑ i ∈ T, (u i fl - q)) :
    μ.E (fun fl => er (y fl)) ≤ er (L + fee I q + 1) := by
  let c := fun T : Finset ι => (T.card:ℝ)*(-q) - fee I q
  let f := fun (T : Finset ι) (fl : FreeList) => (c T - L) + ∑ i ∈ T, u i fl
  have h₁ : ∀ T ∈ S, RealFM (f T) := by
    intro T _ n e
    exact measurable_const.add (Finset.measurable_sum _ fun i _ => hm i n e)
  have h₂ : ∀ T ∈ S, μ.E (fun fl => er (Real.exp (f T fl))) ≤ er (Real.exp (c T)) := by
    intro T hT
    simp only [f,Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [μ.smul]
    refine (mul_le_mul_left' (hb T hT) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,sub_add_cancel]
  refine (μ.union S f c h₁ h₂ y ?_ (add_nonneg hL (fee_nn I q))).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (pay_fee I q S hs)))
  intro fl hf
  obtain ⟨T,hT,hy'⟩ := hy fl hf
  refine ⟨T,hT,hy'.trans_eq ?_⟩
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  simp only [f,c]
  ring

#print axioms Mean.pack
end FH.QG.SH.MF
