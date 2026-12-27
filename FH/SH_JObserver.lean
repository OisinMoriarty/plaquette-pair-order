/-
  The free observer changes only the wall tags and leaves both the chronological word and the sum over moves unchanged.
-/
import FH.SH_JRound
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}

def tidy (lam : Record) : Record :=
  { lam with acts := lam.acts.map fun a => {a with kind := .half} }

def watch (P : Params) (Q : Box) (lam : Record) : Observer :=
  ⟨P,Q,Graph.empty,tidy lam⟩

def eventsOf (fl : FreeList) := lst fl.2.1 fl.2.2

theorem tidy_wall (h : Unrestricted 16 Q lam) : Unrestr Q (tidy lam) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact ⟨rfl,h z hz⟩

theorem tidy_pres (Q : Box) (lam : Record) : presG Q (tidy lam) Graph.empty = lam.timed := by
  have h : plain (tidy lam) := by
    intro a ha
    obtain ⟨z,-,rfl⟩ := List.mem_map.mp ha
    rfl
  rw [no_caps h]
  have he : nodes Q Graph.empty = [] := rfl
  rw [he,List.append_nil,Record.timed,Record.timed,tidy,List.map_map]
  rfl

theorem word_eq (P : Params) (Q : Box) (lam : Record) (fl : FreeList) (s : ℝ) :
    ((watch P Q lam).hist fl).word s =
      wordAt lam.wlo (chron (lam.timed ++ (eventsOf fl).map tmE)) s := by
  change wordAt lam.wlo (allActs (presG Q (tidy lam) Graph.empty) fl.2.1 fl.2.2) s = _
  rw [tidy_pres,eventsOf,lst,List.map_ofFn]
  rfl

theorem level_eq (P : Params) (Q : Box) (lam : Record) (s : ℝ) (fl : FreeList) (p : Pos) :
    level (watch P Q lam) s fl p =
      ((wordAt lam.wlo (chron (lam.timed ++ (eventsOf fl).map tmE)) (moment s p) (xy p)).n:ℝ) - P.ν := by
  rw [Tr.level,word_eq,Finset.sum_eq_zero (fun e _ => False.elim (Nat.not_lt_zero _ e.isLt)),add_zero]
  rfl

theorem carry_eq (P : Params) (Q : Box) (lam : Record) (o : Fin 3)
    (fl : FreeList) (κ : ℝ → ℝ) (x : Site) :
    carry (watch P Q lam) o fl κ x =
      ∑ i, mark (anchor (fl.2.2 i)) x * BR.mvE (axis o) (fl.2.2 i) * κ (fl.2.1 i) := by
  rw [carry,stock,Finset.sum_eq_zero (s:=active _) (fun e _ => False.elim
    (Nat.not_lt_zero _ e.isLt)),add_zero]
  rfl

#print axioms tidy_pres
#print axioms level_eq
#print axioms carry_eq
end FH.QG.SH.Avg
