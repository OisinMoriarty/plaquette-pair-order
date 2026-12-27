/-
Alternative sufficient input. At zero field it suffices to bound the simultaneous checkerboard events for arbitrary selected sets of well-separated squares at mesh times.
-/
import FH.DT_D9Frozen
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
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

def ColumnLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C : ℝ, ∃ ρ > 0, ∃ N m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ (m : ℕ) [NeZero m], m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ t ∈ Set.Ico 0 (Net.dt m (Net.binsT m)), ∀ i, N ≤ i → i < Nat.log 2 m →
      Net.ColumnPressure S.P (Ψ S) m i C ρ t


theorem pressure_of_columns (a : VolumeLaw A G14 P₀ c Ψ) (b : ColumnLaw A G14 P₀ c Ψ) :
    PressureLaw A G14 P₀ c Ψ := by
  obtain ⟨C,K,M,x⟩ := a
  obtain ⟨C',ρ,hρ,N,M',y⟩ := b
  refine ⟨max C C',K,ρ,hρ,max 8 N,max M M',?_⟩
  intro z D hs pr t m _ h hd hl u hu
  obtain ⟨hM,hM'⟩ := max_le_iff.1 h
  constructor
  · intro i hi l q c' α hα
    refine (x z D hs pr t m hM hd hl u hu i (max_le_iff.1 hi).1 l q c' α hα).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add_right
      (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (Net.fee_pos hs.exp.σpos i).le) _) _))
  · intro i hi l c' g
    refine (y z D hs pr t m hM' hd hl u hu i (max_le_iff.1 hi).2 l c' g).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub_right
      (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (Net.fee_pos hs.exp.σpos i).le) _) _))

end FH.DT
#print axioms FH.DT.pressure_of_columns

