/-
FH.Short17_Pack. Disjoint classes partition any selected list of ordinary moves.
-/
import FH.Short17_Class
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize bill price Fits intensity bill_zero bill_nn)
variable {b : ℕ}

def nocc (b : ℕ) (z : Cell) (M : Multiset Ev) : ℕ :=
  (M.filter fun x => cls b z x.1 x.2).card

def pack (b : ℕ) (I : Finset Cell) (F : Cell → ℕ → ℝ≥0∞) (M : Multiset Ev) : ℝ≥0∞ :=
  ∏ z ∈ I, F z (nocc b z M)

def paid (r : ℝ) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) (M : Multiset Ev) :=
  F z M.card * er (r^M.card)

def oneCell (b : ℕ) (Q : Box) (r : ℝ) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) :=
  J Q.t0 Q.t1 fun M => HX.Sh.ind (∀ x ∈ M, cls b z x.1 x.2) * paid r F z M

theorem pack_mm (I : Finset Cell) (F : Cell → ℕ → ℝ≥0∞) : MM (pack b I F) :=
  fun n ev => Finset.measurable_prod _ fun z _ => ((card_mm (F z)).filt (cls_meas b z)) n ev

theorem pack_add {H : Multiset Ev} (u : ∀ y ∈ H, ¬ sel b I y.1 y.2)
    (F : Cell → ℕ → ℝ≥0∞) (M : Multiset Ev) : pack b I F (M+H) = pack b I F M := by
  refine Finset.prod_congr rfl fun z hz => ?_
  unfold nocc
  rw [Multiset.filter_add,Multiset.filter_eq_nil.2 (fun y hy k => u y hy ⟨z,hz,k⟩),add_zero]

theorem paid_eq {M : Multiset Ev} (u : ∀ x ∈ M, sel b I x.1 x.2)
    (F : Cell → ℕ → ℝ≥0∞) (hr : 0 ≤ r) :
    (∏ z ∈ I, paid r F z (M.filter fun x => cls b z x.1 x.2)) =
      pack b I F M * er (r^M.card) := by
  have g := KG.card_classes (E := I) (p := fun z (x : Ev) => cls b z x.1 x.2)
    (fun _ _ _ _ _ => cls_unique) M u
  unfold paid pack nocc
  rw [Finset.prod_mul_distrib,g,← Finset.prod_pow_eq_pow_sum,ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => pow_nonneg hr _

theorem packed_J (Q : Box) (hr : 0 ≤ r) (I : Finset Cell) (F : Cell → ℕ → ℝ≥0∞) :
    J Q.t0 Q.t1 (fun M => HX.Sh.ind (∀ x ∈ M, sel b I x.1 x.2) * (pack b I F M * er (r^M.card))) =
    ∏ z ∈ I, oneCell b Q r F z := by
  have eq := J_classes Q.t0 Q.t1 (cls_meas b) (G := paid r F)
    (fun z => card_mm (fun n => F z n * er (r^n))) I (fun _ _ _ _ _ _ => cls_unique)
  refine Eq.trans (J_congr ?_) eq
  intro M
  by_cases h : ∀ x ∈ M, sel b I x.1 x.2
  · rw [paid_eq h F hr]
    rfl
  · change _ = HX.Sh.ind (∀ x ∈ M, sel b I x.1 x.2) * _
    rw [ind_f h,zero_mul,zero_mul]

theorem count_ms (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (z : Cell) :
    nocc b z (ms ts ev) = count b ⟨n,ts,ev⟩ z := by
  rw [nocc,ms,Multiset.filter_map,Multiset.card_map,count]
  simp only [Finset.card, Finset.filter_val, Function.comp_def,cls]
#print axioms count_ms
#print axioms packed_J
end FH.Short17
