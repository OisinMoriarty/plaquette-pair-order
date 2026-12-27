/-
Product observables of the selected class counts. Conditional on these moves, every other class contributes at most the graph-kernel bound.
-/
import FH.DT_Complement
import FH.KG_Glue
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def nocc (m : ℕ) (z : CellT) (M : Multiset Ev) : ℕ :=
  (M.filter fun x => cls m z x.1 x.2).card

def pack (m : ℕ) (I : Finset CellT) (F : CellT → ℕ → ℝ≥0∞) (M : Multiset Ev) : ℝ≥0∞ :=
  ∏ z ∈ I, F z (nocc m z M)

def paid (P : Params) (m : ℕ) (F : CellT → ℕ → ℝ≥0∞) (z : CellT) (M : Multiset Ev) :=
  F z M.card * er ((rate P m)^M.card)

def oneCell (P : Params) (m : ℕ) (F : CellT → ℕ → ℝ≥0∞) (z : CellT) :=
  J 0 m fun M => HX.Sh.ind (∀ x ∈ M, cls m z x.1 x.2) * paid P m F z M

theorem card_ms : (ms ts ev).card = n := by simp [ms]
theorem card_mm (f : ℕ → ℝ≥0∞) : MM (fun M : Multiset Ev => f M.card) := by
  intro n ev
  simp only [card_ms]
  exact measurable_const

theorem pack_mm (m : ℕ) (I : Finset CellT) (F : CellT → ℕ → ℝ≥0∞) : MM (pack m I F) :=
  fun n ev => Finset.measurable_prod _ fun z _ => ((card_mm (F z)).filt (cls_meas m z)) n ev

theorem pack_add {H : Multiset Ev} (u : ∀ y ∈ H, ¬ sel m I y.1 y.2)
    (F : CellT → ℕ → ℝ≥0∞) (M : Multiset Ev) : pack m I F (M+H) = pack m I F M := by
  refine Finset.prod_congr rfl fun z hz => ?_
  unfold nocc
  rw [Multiset.filter_add,Multiset.filter_eq_nil.2 (fun y hy k => u y hy ⟨z,hz,k⟩),add_zero]

theorem paid_eq {M : Multiset Ev} (u : ∀ x ∈ M, sel m I x.1 x.2)
    (F : CellT → ℕ → ℝ≥0∞) (P : Params) :
    (∏ z ∈ I, paid P m F z (M.filter fun x => cls m z x.1 x.2)) =
      pack m I F M * er ((rate P m)^M.card) := by
  have g := KG.card_classes (E := I) (p := fun z (x : Ev) => cls m z x.1 x.2)
    (fun _ _ _ _ _ => cls_unique) M u
  unfold paid pack nocc
  rw [Finset.prod_mul_distrib,g,← Finset.prod_pow_eq_pow_sum,ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => pow_nonneg (rate_pos _ _).le _

theorem packed_J (m : ℕ) (P : Params) (I : Finset CellT) (F : CellT → ℕ → ℝ≥0∞) :
    J 0 m (fun M => HX.Sh.ind (∀ x ∈ M, sel m I x.1 x.2) * (pack m I F M * er ((rate P m)^M.card))) =
    ∏ z ∈ I, oneCell P m F z := by
  have eq := J_classes 0 m (cls_meas m) (G := paid P m F)
    (fun z => card_mm (fun n => F z n * er ((rate P m)^n))) I (fun _ _ _ _ _ _ => cls_unique)
  refine Eq.trans (J_congr ?_) eq
  intro M
  by_cases h : ∀ x ∈ M, sel m I x.1 x.2
  · rw [paid_eq h]
    rfl
  · change _ = HX.Sh.ind (∀ x ∈ M, sel m I x.1 x.2) * _
    rw [ind_f h,zero_mul,zero_mul]
end Charge
end FH.DT
#print axioms FH.DT.Charge.packed_J
