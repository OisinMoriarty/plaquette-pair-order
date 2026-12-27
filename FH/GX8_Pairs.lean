/-
FH.GX8_Pairs. Selection of runs of successive ordinary moves, after dropping all pins. The time origin can be arbitrary.
-/
import FH.GX8_Invoice
import FH.J18_Select
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FHGR (gs gs_cons nx gaps_sorted)
open FH.J18 (billG)

theorem from_start (L : List ℝ) (n : ℕ) (ts : Fin n → ℝ) (a : ℝ) :
    gs (J18.fee 0) (a::List.ofFn ts) ≤ sumPeak 1 a L ts := by
  induction n generalizing a with
  | zero => simp [gs,sumPeak]
  | succ n ih =>
    rw [List.ofFn_succ,gs,sumPeak,Fin.sum_univ_succ]
    have k : prev a ts 0 = a := by simp [prev]
    simp only [k,prev_succ]
    exact add_le_add (by simpa [J18.fee] using incoming 1 a (ts 0) L) (ih (Fin.tail ts) (ts 0))

theorem series (L : List ℝ) (ts : Fin n → ℝ) (a : ℝ) :
    gs (J18.fee 0) (List.ofFn ts) ≤ sumPeak 1 a L ts := by
  have y := from_start L n ts a
  rw [gs_cons] at y
  have h : 0 ≤ nx (J18.fee 0) a (List.ofFn ts) := by
    cases List.ofFn ts with
    | nil => exact le_rfl
    | cons => exact J18.fee_nn ..
  exact (le_add_of_nonneg_left h).trans y

def short (T : ℝ) (fl : FreeList) :=
  ((gaps (moveTimes fl)).map (J18.fee T)).sum

theorem billed (s : StrictMono ts) (ev : Fin n → FreeEvent) :
    short T ⟨n,ts,ev⟩ = billG T (moves (lst ts ev)) := by
  rw [short,times]
  exact gaps_sorted (List.pairwise_map.mpr (sorted s)) _

theorem pairs (Q : Box) (p : 0 ≤ T) :
    Ins.Selects Q (fun fl => E (short T fl/2)) (invoice Q T) := by
  apply uses
  intro n ts ev hs
  obtain ⟨K,k,h⟩ := J18.select p (moves (lst ts ev))
  obtain ⟨m,t,e,u,a⟩ := srt_get K ((sorted hs).sublist k)
  refine ⟨m,t,e,u,by rw [a] at k; exact k,?_⟩
  rw [a,List.length_ofFn,billG,billG,List.map_ofFn] at h
  apply check
  rw [billed hs]
  exact h.trans (series _ _ _)
#print axioms pairs
end FH.GX8
