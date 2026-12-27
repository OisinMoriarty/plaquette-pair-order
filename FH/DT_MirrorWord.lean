/-
Exact reflected words for all times outside the event set. The chronological and spatial record conventions are reconciled before invoking reversal.
-/
import FH.DT_Turn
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

namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}

structure PathOk (l : List Timed) (w v : Word) : Prop where
  strict : l.Pairwise fun q r => q.t < r.t
  nint : ∀ q ∈ l, ∀ j : ℤ, q.t ≠ j
  thin : Thin l
  run : FH.run l w = some v

namespace PathOk
variable (p : PathOk l w v)
include p

theorem safe : RevSafe ⟨w,l⟩ :=
  ⟨by change (FH.run (chron l) w).isSome = _; rw [chron_id (p.strict.imp fun h => h.le),p.run]; rfl,
    p.strict.imp fun h => h.ne,p.nint⟩

theorem t_history (j : ℤ) :
    ((History.mk w l).trev.shift 0 j) = ⟨v,(l.map (act j)).map opposite⟩ := by
  have h : Unit1.shift 0 = id := by funext u; cases u; simp [Unit1.shift]
  have k := chron_id (l:=l) (p.strict.imp fun h => h.le)
  simp [History.trev,History.shift,k,p.run,act,opposite,h,Function.comp_def]

theorem sorted (j : ℤ) : chron (l.map (act j)) = back j l :=
  FH.R3.chron_eq (List.reverse_perm _) (back_strict p.strict j)

theorem reverse_run (j : ℤ) : FH.run (back j l) v = some w := by
  have h := FH.R3.run_flip l w v p.run
  have e : ((back j l).map opposite).map (·.us) =
      ((l.map FH.R3.tflip).reverse).map (·.us) := by
    simp only [back,List.map_reverse,List.map_map,Function.comp_def,opposite,act,FH.R3.tflip]
  rw [← opposite_run (back_thin p.thin j), FH.R3.run_congr _ _ _ e]
  exact h

theorem word (j : ℤ) (r : ℝ) (g : ∀ q ∈ l, q.t ≠ r) :
    wordAt v (back j l) (j-r) = wordAt w l r := by
  funext x
  have h := FH.R3.wordAt_trev p.safe (x:=x) (s:=r) (fun q hq e => False.elim (g q hq e))
  have u := FH.PB.wordAt_shift 0 j (History.mk w l).trev (-r) x
  rw [p.t_history j] at u
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero,Prod.mk.eta] at u
  have b : (l.map (act j)).Pairwise fun a b => a.t ≠ b.t := by
    rw [List.pairwise_map]
    exact p.strict.imp fun k => ne_of_gt (add_lt_add_right (neg_lt_neg k) _)
  have m : ((l.map (act j)).map opposite).Pairwise fun a b => a.t ≠ b.t :=
    List.pairwise_map.2 b
  have eq := word_perm (h:=⟨v,(l.map (act j)).map opposite⟩)
    (h':=⟨v,chron ((l.map (act j)).map opposite)⟩) (chron_perm _).symm rfl m (-r+j)
  change wordAt v ((l.map (act j)).map opposite) _ = wordAt v (chron _) _ at eq
  rw [chron_map (φ:=opposite) (fun _ => rfl),p.sorted,opposite_word (back_thin p.thin j)] at eq
  rw [show (j:ℝ)-r = -r+j by ring,← eq]
  exact u.trans h

end PathOk
end Mirror
end FH.DT
#print axioms FH.DT.Mirror.PathOk.word
#print axioms FH.DT.Mirror.PathOk.reverse_run

