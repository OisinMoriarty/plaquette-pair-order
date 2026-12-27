/-
Per-site equality for histories with a permuted display of the same units.
-/
import FH.DT_Label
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
theorem from_pw {l : List Timed} {x : Site}
    (k : (TV l x).Pairwise fun a b => a.1 ≠ b.1) : FH.R4.One l x ∧ FH.R4.Dst l x := by
  obtain ⟨a,b⟩ := List.pairwise_flatMap.1 k
  constructor
  · intro q hq
    have d := a q hq
    unfold UV at d
    rcases e : q.us.filter (fun u => decide (u.x = x)) with _ | ⟨u, _ | ⟨v,r⟩⟩
    · rw [e]; simp
    · rw [e]; simp
    · rw [e] at d
      exact False.elim ((List.pairwise_cons.1 d).1 _ (List.mem_cons_self ..) rfl)
  · refine b.imp ?_
    intro q r d h h'
    obtain ⟨u,hu,eu⟩ := h
    obtain ⟨v,hv,ev⟩ := h'
    exact d _ (List.mem_map.2 ⟨u,List.mem_filter.2 ⟨hu,decide_eq_true eu⟩,rfl⟩)
      _ (List.mem_map.2 ⟨v,List.mem_filter.2 ⟨hv,decide_eq_true ev⟩,rfl⟩)

theorem nice_perm {w : Word} {l l' : List Timed} (h : Nice ⟨w,chron l⟩)
    (k : ∀ x, (TV l' x).Perm (TV l x)) :
    Nice ⟨w,chron l'⟩ ∧ ∀ x, TV (chron l') x = TV (chron l) x := by
  have d (x : Site) : FH.R4.One l' x ∧ FH.R4.Dst l' x := by
    have j : (TV (chron l) x).Pairwise fun a b => a.1 ≠ b.1 := (h.srt x).imp fun f => ne_of_lt f
    exact from_pw (((List.Perm.flatMap_right (UV x) (chron_perm l)).trans (k x).symm).pairwise j
      (fun f => f.symm))
  have c (x : Site) : FH.R4.Srt (TV (chron l') x) := srt_chron (d x).1 (d x).2
  have e (x : Site) : TV (chron l') x = TV (chron l) x := (c x).eq (h.srt x)
    fun _ => mem_TV_chron.trans ((k x).mem_iff.trans mem_TV_chron.symm)
  have dd (x : Site) : FH.R4.One (chron l') x ∧ FH.R4.Dst (chron l') x :=
    from_pw ((c x).imp fun f => ne_of_lt f)
  refine ⟨⟨fun x => (dd x).1,fun x => (dd x).2,c,fun x => ?_⟩,e⟩
  change ∃ z, chain (TV (chron l') x) (w x) = some z
  rw [e]
  exact h.rn x

theorem match_history {w : Word} {l l' : List Timed} (h : Nice ⟨w,chron l⟩)
    (k : ∀ x, (TV l' x).Perm (TV l x)) :
    (∀ X, AgreeOn X ⟨w,chron l'⟩ ⟨w,chron l⟩) ∧
    (∀ Q, occupation Q w (chron l') = occupation Q w (chron l)) ∧
    ∀ v, run (chron l') w = some v ↔ run (chron l) w = some v := by
  obtain ⟨h',e⟩ := nice_perm h k
  refine ⟨fun _ => FH.R4.agree h' h fun z _ => ⟨rfl,fun q => ?_⟩,fun Q => ?_,fun v => ?_⟩
  · exact (e z.1) ▸ Iff.rfl
  · have r {u : History} (hu : Nice u) (t : ℝ) (x : Site) :
        some (wordAt u.w u.acts t x) =
          chain ((TV u.acts x).filter (fun q => decide (q.1 ≤ t))) (u.w x) := by
      have dd (x) := TV_chron (hu.one x) (hu.dst x) (hu.srt x)
      rw [FH.R4.wordAt_site hu.one hu.dst (fun x => by rw [dd]; exact hu.rn x), dd]
    have q : wordAt w (chron l') = wordAt w (chron l) := by
      funext t x
      have i := r h' t x
      dsimp only at i
      rw [e] at i
      exact Option.some.inj (i.trans (r h t x).symm)
    unfold occupation
    rw [q]
  · simp only [run_iff,e]
end Charge
end FH.DT
#print axioms FH.DT.Charge.match_history
