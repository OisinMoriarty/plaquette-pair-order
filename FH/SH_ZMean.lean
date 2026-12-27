/-
  A finite exponential test bound for a mean on histories. Only the dominating tests need measurability.
-/
import FH.SH_YMoments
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

def RealFM (r : FreeList → ℝ) :=
  ∀ n (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => r ⟨n,ts,ev⟩

theorem RealFM.exp {r : FreeList → ℝ} (h : RealFM r) :
    FM (fun fl => er (Real.exp (r fl))) := fun n ev => (h n ev).exp.ennreal_ofReal

structure Mean where
  E : (FreeList → ℝ≥0∞) → ℝ≥0∞
  live : FreeList → Prop
  mono : ∀ {f g}, (∀ fl, live fl → f fl ≤ g fl) → E f ≤ E g
  add : ∀ {f g}, FM f → E (fun fl => f fl + g fl) = E f + E g
  smul : ∀ (a : ℝ) f, E (fun fl => er a * f fl) = er a * E f
  const : ∀ a : ℝ, E (fun _ => er a) = er a

namespace Mean
variable (μ : Mean)

theorem sum (I : Finset ι) (u : ι → FreeList → ℝ≥0∞) (h : ∀ i ∈ I, FM (u i)) :
    μ.E (fun fl => ∑ i ∈ I, u i fl) = ∑ i ∈ I, μ.E (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using μ.const 0
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [μ.add (h i (Finset.mem_insert_self _ _)), ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem union (I : Finset ι) (u : ι → FreeList → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ I, RealFM (u i))
    (m : ∀ i ∈ I, μ.E (fun fl => er (Real.exp (u i fl))) ≤ er (Real.exp (c i)))
    (y : FreeList → ℝ) (p : ∀ fl, μ.live fl → ∃ i ∈ I, y fl ≤ L + u i fl) (hL : 0 ≤ L) :
    μ.E (fun fl => er (y fl)) ≤ er (L + ∑ i ∈ I, Real.exp (c i)) := by
  have h₁ : FM (fun _ => er L) := fun _ _ => measurable_const
  refine (μ.mono (g:=fun fl => er L + ∑ i ∈ I, er (Real.exp (u i fl))) ?_).trans ?_
  · intro fl hf
    obtain ⟨i,hi,hh⟩ := p fl hf
    have he := Real.add_one_le_exp (u i fl)
    refine (ENNReal.ofReal_le_ofReal (show y fl ≤ L + Real.exp (u i fl) by linarith)).trans ?_
    rw [ENNReal.ofReal_add hL (Real.exp_pos _).le]
    exact add_le_add le_rfl (Finset.single_le_sum (f:=fun j => er (Real.exp (u j fl))) (fun _ _ => bot_le) hi)
  · rw [μ.add h₁,μ.const,μ.sum _ _ fun i hi => (h i hi).exp,
      ENNReal.ofReal_add hL (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    exact add_le_add le_rfl (Finset.sum_le_sum m)

end Mean

#print axioms Mean.union
end FH.QG.SH.MF
