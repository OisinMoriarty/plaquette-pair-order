/-
FH.Ins_Trace. Per-site preservation with arbitrary old wall and graph actions, including ties.
-/
import FH.Ins_Amounts
import FH.J17_Bind
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

def nodesTerm (Q : Box) (G : Graph) :=
  ((List.finRange G.N).filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?

theorem pres_join (Q : Box) (lam : Record) (G L : Graph) :
    presG Q lam (join G L) = presG Q lam G ++ nodesTerm Q L := by
  simp only [presG,join,finL G.N L.N,List.filter_append,List.filter_map,List.filterMap_append,
    List.filterMap_map,Function.comp_def,Fin.append_left,Fin.append_right,nodesTerm,List.append_assoc]

theorem pres_ins (G : Graph) (lam : Record) (Λ : ℝ) (he : ∀ i, Interior Q (ts i) (ev i)) :
    presG Q lam (join G (inserted ts ev Λ)) =
      presG Q lam G ++ (List.finRange (n*2)).map (physical ts ev) := by
  rw [pres_join]
  let l : Record := ⟨lam.wlo,lam.whi,[]⟩
  have h : Unrestr Q l := by simp [Unrestr,l]
  exact congrArg (List.append _) (presG_eq (Λ:=Λ) h he)

theorem trace (G : Graph) (lam : Record) (Λ : ℝ) (he : ∀ i, Interior Q (ts i) (ev i))
    (p : (lst ts ev ++ M).Perm ℓ) (s : Srt ℓ) (x : Site) :
    alx x (chron (presG Q lam G ++ ℓ.map tmE)) =
      alx x (chron (presG Q lam (join G (inserted ts ev Λ)) ++ M.map tmE)) := by
  have h := (J17.alx_physical he x).append_right (alx x (M.map tmE))
  rw [← alx_append,← alx_append,← List.map_append] at h
  have q := h.trans (J17.alx_perm x (p.map _))
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) (alx_sorted (chron_so _) x) fun t => ?_
  rw [pres_ins G lam Λ he,List.append_assoc,alx_chron,alx_chron,fib_append,fib_append,
    alx_append,alx_append,J17.fiber_unique q s t]
#print axioms trace
end FH.Ins
