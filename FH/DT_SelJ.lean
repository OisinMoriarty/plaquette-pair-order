/-
Factorization of the selected moment by class, after summing over all unselected histories.
-/
import FH.DT_Pack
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

theorem packed_mm (m : ℕ) (P : Params) (I : Finset CellT) (F : CellT → ℕ → ℝ≥0∞) :
    MM fun M => HX.Sh.ind (∀ x ∈ M, sel m I x.1 x.2) * (pack m I F M * er ((rate P m)^M.card)) := by
  refine MM.indmul ?_ (sel_meas m I)
  intro n ev
  exact (pack_mm m I F n ev).mul (card_mm (fun n => er ((rate P m)^n)) n ev)

theorem select_mm (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (w : Word) (I : Finset CellT)
    (F : CellT → ℕ → ℝ≥0∞) :
    MM fun M => pack m I F M * FH.HX.Sh.up (W Φp S m w) M :=
  fun n ev => (pack_mm m I F n ev).mul (W_mm pf w n ev)

theorem select_J {U : ℝ} (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (kb : KBound S.P m (Φp S m) U)
    (w : Word) (hc : covers m I) (F : CellT → ℕ → ℝ≥0∞) :
    J 0 m (fun M => pack m I F M * FH.HX.Sh.up (W Φp S m w) M) ≤
      er (Real.exp (base S.P m U)) * ∏ z ∈ I, oneCell S.P m F z := by
  rw [← packed_J,← J_mul (packed_mm _ _ _ _),shuffleT (select_mm pf w I F) 0 m (sel_meas m I)]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    setLIntegral_mono' (Sx_meas _ _ n) fun ts hs => ?_
  by_cases p : ∀ i, sel m I (ts i) (ev i)
  swap
  · rw [ind_f p,zero_mul]; exact zero_le _
  have q : ∀ y ∈ ms ts ev, sel m I y.1 y.2 := ms_forall.2 p
  dsimp only
  rw [ind_t p,one_mul,ind_t q,one_mul,card_ms]
  let H := fun M => HX.Sh.ind (∀ y ∈ M, ¬ sel m I y.1 y.2) *
    FH.HX.Sh.up (W Φp S m w) (ms ts ev + M)
  have mh : MM H := ((W_mm pf w).addl ts ev).indmul (p := fun t e => ¬ sel m I t e)
    (fun e => (sel_meas m I e).compl)
  refine le_trans (b := J 0 m fun M => pack m I F (ms ts ev) * H M) (le_of_eq (J_congr ?_)) ?_
  · intro M
    unfold H
    by_cases h : ∀ y ∈ M, ¬ sel m I y.1 y.2
    · rw [pack_add h,ind_t h,one_mul,one_mul]
    · rw [ind_f h,zero_mul,zero_mul,mul_zero]
  · rw [J_mul mh,mul_left_comm (er _)]
    exact mul_le_mul_of_nonneg_left (complement hd hm pf kb w hc hs p) (zero_le _)
end Charge
end FH.DT
#print axioms FH.DT.Charge.select_J
