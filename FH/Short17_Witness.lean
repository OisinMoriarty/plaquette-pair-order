/-
FH.Short17_Witness. For each history choose the chronological sublist in all blocks above threshold.
-/
import FH.Short17_Sum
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
open FH.Hot8 (prize price Fits intensity bill_zero bill_nn)
variable {b : ℕ}

def pay (b : ℕ) (S : Finset Cell) (T : ℝ) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  prizes b S T (ms ts ev)

theorem witness (b : ℕ) (Q : Box) (T : ℝ) :
    Ins.Selects Q (fun fl => E (total b T fl / 4)) (pay b (labels b Q) T) := by
  intro n ts ev q a
  let S := labels b Q
  let ℓ := lst ts ev
  let I := chosen b S T ℓ
  let L := ℓ.filter fun x => sel b I x.1 x.2
  have d : L.Sublist ℓ := List.filter_sublist
  have s : Srt ℓ := srt_ofFn ev q.1
  obtain ⟨k,t,e,u,p⟩ := srt_get L (s.sublist d)
  refine ⟨k,t,e,u,?_,by rw [p] at d;exact d,?_⟩
  · change L = lst t e at p
    rw [J17.legal_iff (ts := t),← p]
    have v : ∀ x ∈ ℓ, x.2.ok Q.sites := (lst_forall (p := fun x => x.2.ok Q.sites)).mpr a
    intro x hx
    have hx' := List.mem_filter.mp hx
    have g : sel b I x.1 x.2 := of_decide_eq_true hx'.2
    obtain ⟨z,_,w⟩ := g
    exact ⟨v x hx'.1,w.1⟩
  · unfold pay
    dsimp only
    rw [total_box T q a,ms_list,ms_list,← p]
    have e := prizes_of (b:=b) S T ℓ
    rw [Multiset.filter_coe] at e
    exact e
#print axioms witness
end FH.Short17
