/-
FH.Gc7_Pins. A prescribed pin is exactly an inner physical node with nonzero source.
-/
import FH.RS16_Rate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
theorem wall_pins (lam : Record) : (lam.timed.filter Timed.pin).length = 0 := by
  simp [Record.timed,List.filter_map,Function.comp_def]

theorem pin_count (Q : Box) (G : FHG.Graph) (L : List (Fin G.N)) :
    ((((L.filter fun i => decide ((G.node i).In Q)).filterMap
      (fun i => (G.node i).timed?)).filter Timed.pin).length) =
      (L.filter fun i => decide ((G.node i).In Q ∧ (G.node i).src ≠ 0)).length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : (G.node i).In Q
    · simp only [List.filter_cons,decide_eq_true_eq,h,true_and,if_true,List.filterMap_cons]
      cases eq : G.node i with
      | station => simpa [FHG.Node.timed?,FHG.Node.src] using ih
      | phys x t a a' s b =>
        by_cases hs : s = 0 <;> simpa [FHG.Node.timed?,FHG.Node.src,hs] using ih
    · simp [h,ih]

theorem prescribed (Q : Box) (lam : Record) (G : FHG.Graph) :
    ((FHG.presG Q lam G).filter Timed.pin).length = FHG.nSrc Q G := by
  rw [FHG.presG,List.filter_append,List.length_append,pin_count]
  let p : Fin G.N → Prop := fun i => (G.node i).In Q ∧ (G.node i).src ≠ 0
  have h : ((List.finRange G.N).filter (fun i => decide (p i))).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup h,FHG.nSrc]
  simp [List.filter_map,Function.comp_def,p,List.toFinset_filter]

#print axioms wall_pins
#print axioms prescribed
end FH.Gc7
