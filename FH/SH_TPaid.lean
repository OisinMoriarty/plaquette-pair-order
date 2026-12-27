/-
  Measurable majorants let the deterministic trace argument use arbitrary pointwise choices on the support.
-/
import FH.SH_ZFixed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

structure Paid (μ : Mean) (f : FreeList → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∃ g, FM g ∧ (∀ fl, μ.live fl → er (f fl) ≤ g fl) ∧ μ.E g ≤ er C

namespace Paid
variable {f g : FreeList → ℝ}

theorem le (h : Paid μ f C) : μ.E (fun fl => er (f fl)) ≤ er C := by
  obtain ⟨g,_,hg,hh⟩ := h.bound
  exact (μ.mono hg).trans hh

theorem of_meas (hm : RealFM f) (hc : 0 ≤ C) (h : μ.E (fun fl => er (f fl)) ≤ er C) :
    Paid μ f C := ⟨hc,_,(fun n ev => (hm n ev).ennreal_ofReal),fun _ _ => le_rfl,h⟩

theorem const (μ : Mean) (h : 0 ≤ C) : Paid μ (fun _ => C) C :=
  of_meas (fun _ _ => measurable_const) h (μ.const C).le

theorem mono (h : Paid μ f A) (h₁ : ∀ fl, μ.live fl → g fl ≤ f fl) (h₂ : A ≤ B) :
    Paid μ g B := by
  obtain ⟨u,hm,hu,hh⟩ := h.bound
  exact ⟨h.nn.trans h₂,u,hm,fun fl hf => (ENNReal.ofReal_le_ofReal (h₁ fl hf)).trans (hu fl hf),
    hh.trans (ENNReal.ofReal_le_ofReal h₂)⟩

theorem cost (h : Paid μ f A) (h₂ : A ≤ B) : Paid μ f B := h.mono (fun _ _ => le_rfl) h₂

theorem shrink (h : Paid μ f A) (h₁ : ∀ fl, μ.live fl → g fl ≤ f fl) :
    Paid μ g A := h.mono h₁ le_rfl

theorem add (h : Paid μ f A) (k : Paid μ g B) : Paid μ (fun fl => f fl + g fl) (A+B) := by
  obtain ⟨u,hm,hu,hh⟩ := h.bound
  obtain ⟨v,hn,hv,hk⟩ := k.bound
  refine ⟨add_nonneg h.nn k.nn,fun fl => u fl + v fl,fun _ e => (hm _ e).add (hn _ e),
    fun fl hf => ENNReal.ofReal_add_le.trans (add_le_add (hu fl hf) (hv fl hf)),?_⟩
  rw [μ.add hm,ENNReal.ofReal_add h.nn k.nn]
  exact add_le_add hh hk

theorem mul (h : Paid μ f A) (hc : 0 ≤ C) : Paid μ (fun fl => C * f fl) (C*A) := by
  obtain ⟨u,hm,hu,hh⟩ := h.bound
  refine ⟨mul_nonneg hc h.nn,fun fl => er C * u fl,fun _ e => measurable_const.mul (hm _ e),
    fun fl hf => ?_,?_⟩
  · rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_left' (hu fl hf) _
  · rw [μ.smul,ENNReal.ofReal_mul hc]
    exact mul_le_mul_left' hh _

theorem sum (I : Finset ι) {f : ι → FreeList → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ I, Paid μ (f i) (C i)) :
    Paid μ (fun fl => ∑ i ∈ I, f i fl) (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const μ (le_refl 0)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Paid

#print axioms Paid.sum
#print axioms Paid.le
end FH.QG.SH.MF.Tr
