/-
Clock spacing, time-plane separation, exclusion, and geometric well-formedness
are invariant when a wall is lifted to another integer chart.
-/
import FH.Trials_Letters
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Translate
open Classical
open FHG (V3)
variable {Q : Box} {a : Site} {j : ℤ} {l m : Record}
variable {P : Params} {T : Tile} {c : Tol} {H : ℝ≥0∞}

theorem diff (j : ℤ) : ∀ L : List ℝ,
    (((L.map (· + (j:ℝ))).zip (L.map (· + (j:ℝ))).tail).map fun v => v.2 - v.1) =
    ((L.zip L.tail).map fun v => v.2 - v.1)
  | [] => rfl
  | [_] => rfl
  | u :: v :: L => by
    have h := diff j (v :: L)
    simp only [List.map_cons,List.tail_cons,List.zip_cons_cons,add_sub_add_right_eq_sub] at h ⊢
    exact congrArg (List.cons _) h

theorem shifted_gaps {t t' : List ℝ} (ht : t'.Perm (t.map (· + (j:ℝ)))) : gaps t' = gaps t := by
  let s (l : List ℝ) := l.mergeSort fun a b => decide (a ≤ b)
  have hs : s t' = (s t).map (· + (j:ℝ)) := by
    haveI : IsAntisymm ℝ (fun x y => x ≤ y) := ⟨fun _ _ => le_antisymm⟩
    refine List.eq_of_perm_of_sorted (r := (· ≤ ·))
      ((List.mergeSort_perm _ _).trans (ht.trans ((List.mergeSort_perm t _).symm.map _))) ?_ ?_
    · exact List.sorted_mergeSort' _ _
    · have h : (s t).Pairwise (· ≤ ·) := List.sorted_mergeSort' _ _
      exact List.pairwise_map.mpr (h.imp fun h₁ => add_le_add_right h₁ _)
  change ((s t').zip (s t').tail).map (fun v => v.2-v.1) = _
  rw [hs,diff]
  rfl

theorem t1 (a : Site) (j : ℤ) (Q : Box) : (shift a j Q).t1 = Q.t1 + j := by
  unfold Box.t1
  simp only [shift]
  ring

theorem time_plane (a : Site) (j : ℤ) (Q : Box) (n k : ℕ) :
    tplane (shift a j Q) n k = tplane Q n k + j := by
  unfold tplane
  simp only [shift]
  ring

variable (h : Related Q a j l m)
include h

theorem Related.clock : m.clock.Perm (l.clock.map (· + (j:ℝ))) := by
  unfold Record.clock
  refine ((h.acts.filter _).map _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map,List.map_map,List.map_map]
  rfl

theorem Related.ord {B : ℕ} (h₀ : CapOrd B Q l) : CapOrd B (shift a j Q) m := by
  intro T ht hf t
  rw [dn_in (h.caps T) t,dn_fin (h.caps T) t,dn (h.caps T)]
  exact h₀ T ht hf (t-j)

theorem Related.well (hw : WellFormed Q l) : WellFormed (shift a j Q) m := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (h.acts.mem_iff.mp hA)
  obtain ⟨hx,ht,hu,hf,hb⟩ := hw B hB
  refine ⟨(site _).mpr hx,add_lt_add_right ht _,?_,fun h' => hf h',fun h' => ?_⟩
  · rw [t1]
    exact add_lt_add_right hu _
  · have he := hb h'
    cases B with | mk t u f foot kind =>
      cases f <;> simp only [move,tag,shift,Int.cast_add,Prod.fst_add,Prod.snd_add] at he ⊢
      all_goals
        first
        | rw [he]
        | rw [he.1]; simp; intro h''; have := he.2 h''; omega

theorem Related.exclude (hx : NotExcluded Q l) : NotExcluded (shift a j Q) m := by
  constructor
  · intro k
    rw [t1]
    have h₁ := hx.1 (k-j)
    rw [Int.cast_sub,sub_sub_eq_add_sub,sub_sub_eq_add_sub] at h₁
    exact h₁
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (h.acts.mem_iff.mp hA)
    rw [t1]
    exact ⟨fun he => (hx.2 B hB).1 (add_right_cancel he),
      fun he => (hx.2 B hB).2 (add_right_cancel he)⟩

theorem Related.cap_len : m.caps.length = l.caps.length := by
  unfold Record.caps
  rw [(h.acts.filter _).length_eq,List.filter_map,List.length_map]
  rfl

theorem Related.added (h₀ : l.added = []) : m.added = [] := by
  have hm : m.added.Perm (l.added.map (move a j)) := by
    unfold Record.added
    refine (h.acts.filter _).trans (List.Perm.of_eq ?_)
    rw [List.filter_map]
    rfl
  rw [h₀,List.map_nil] at hm
  exact List.perm_nil.mp hm

end FH.RiskH.Translate
#print axioms FH.RiskH.Translate.Related.well
#print axioms FH.RiskH.Translate.shifted_gaps

