/-
FH.Short17_Class. Classify by the positive endpoint of each bond and a time interval of length 1/b².
-/
import FH.Short17_Stmt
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

def cls (b : ℕ) (z : Cell) (t : ℝ) (e : FreeEvent) : Prop := e.isPin = false ∧ block b (anchor e) t = z
def sel (b : ℕ) (I : Finset Cell) (t : ℝ) (e : FreeEvent) : Prop := ∃ z ∈ I, cls b z t e
theorem cls_meas (b : ℕ) (z : Cell) (e : FreeEvent) : MeasurableSet {t | cls b z t e} := by
  let x := anchor e
  rw [show {t | cls b z t e} =
    {_t : ℝ | e.isPin = false ∧ (x.1 / (b:ℤ),x.2 / (b:ℤ)) = z.1} ∩
      (fun t : ℝ => t*(b:ℝ)^2) ⁻¹' (Set.Ico (z.2:ℝ) (z.2+1)) by
        ext; simp [cls,block,Prod.ext_iff,x,Int.floor_eq_iff,and_assoc]]
  exact (MeasurableSet.const _).inter (measurableSet_Ico.preimage (measurable_id.mul_const _))
theorem sel_meas (b : ℕ) (I : Finset Cell) (e : FreeEvent) : MeasurableSet {t | sel b I t e} := by
  rw [show {t | sel b I t e} = ⋃ i ∈ I, {t | cls b i t e} by ext; simp [sel]]
  exact Finset.measurableSet_biUnion _ fun i _ => cls_meas _ _ _
theorem cls_unique (h : cls b z t e) (k : cls b z' t e) : z = z' := h.2.symm.trans k.2

def labels (b : ℕ) (Q : Box) : Finset Cell :=
  (Q.sites.image fun x => (x.1 / (b:ℤ),x.2 / (b:ℤ))) ×ˢ
    Finset.Icc ⌊Q.t0*(b:ℝ)^2⌋ ⌊Q.t1*(b:ℝ)^2⌋
theorem inside (h : cls b z t e) (p : e.ok Q.sites) (a : Q.t0 < t) (u : t < Q.t1) :
    z ∈ labels b Q := by
  rw [← h.2]
  refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨anchor e,?_,rfl⟩,Finset.mem_Icc.mpr ?_⟩
  · cases e with
    | pin => exact p.1
    | move => exact p.2.1
  · exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right a.le (sq_nonneg _)),
      Int.floor_mono (mul_le_mul_of_nonneg_right u.le (sq_nonneg _))⟩
#print axioms cls_meas
#print axioms inside
end FH.Short17
