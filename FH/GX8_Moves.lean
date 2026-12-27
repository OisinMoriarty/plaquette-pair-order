/-
FH.GX8_Moves. Select a sublist of the ordinary events without imposing any restriction on the surrounding pins.
-/
import FH.Ins_All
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

def moves (l : List Ev) := l.filter fun y => !y.2.isPin
theorem times (fl : FreeList) :
    moveTimes fl = (moves (lst fl.2.1 fl.2.2)).map Prod.fst := by
  simp only [moveTimes,moves,lst,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def]

theorem valid (h : ∀ i, (ev i).ok Q.sites) :
    J10.Moves Q (moves (lst ts ev)) := by
  intro y hy
  obtain ⟨m,s⟩ := List.mem_filter.mp hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact ⟨h i,by simpa using s⟩

theorem sorted (p : StrictMono ts) : Srt (moves (lst ts ev)) :=
  (srt_ofFn _ p).filter _

theorem uses {f : FreeList → ℝ≥0∞}
    {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}
    (h : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), StrictMono ts →
      ∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → FreeEvent), StrictMono s ∧
      (lst s e).Sublist (moves (lst ts ev)) ∧ f ⟨n,ts,ev⟩ ≤ W m s e) :
    Ins.Selects Q f W := by
  intro n ts ev q a
  obtain ⟨m,s,e,b,p,v⟩ := h n ts ev q.1
  refine ⟨m,s,e,b,(J17.legal_iff (ts:=s)).mpr ?_,p.trans (List.filter_sublist),v⟩
  exact fun y hy => valid a y (p.subset hy)
#print axioms times
#print axioms uses
end FH.GX8
