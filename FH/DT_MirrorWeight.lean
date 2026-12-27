/-
Reversing a valid list preserves the occupation and the open potential, after imposing chronology only on the unmarked projection of the potential.
-/
import FH.DT_MirrorCells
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


namespace PathOk
variable (p : PathOk l w v)
include p

theorem potential (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (j : ℤ) (X : Finset Cell) :
    Φ (flipSupport j X) ⟨v, back j l⟩ [] = Φ X ⟨w,l⟩ [] := by
  have r := hΦ.rev X ⟨w,l⟩ [] p.safe
  have d := hΦ.periods 0 j (X.image fun z => (z.1,-z.2-1)) (History.mk w l).trev []
    (by exact ⟨0,rfl⟩) (by exact ⟨0,rfl⟩)
  rw [← flip_shift,p.t_history] at d
  have m : ((l.map (act j)).map opposite).Pairwise fun a b => a.t ≠ b.t := by
    apply List.pairwise_map.2
    apply List.pairwise_map.2
    exact p.strict.imp fun k => ne_of_gt (add_lt_add_right (neg_lt_neg k) _)
  have c := ch (flipSupport j X) ⟨v,(l.map (act j)).map opposite⟩ m
  change Φ _ ⟨v,chron ((l.map (act j)).map opposite)⟩ [] = _ at c
  rw [chron_map (φ:=opposite) (fun _ => rfl),p.sorted] at c
  have a := hΦ.reads _ _ _ [] [] (opposite_agree (back_thin p.thin j) v (flipSupport j X)) rfl
  exact a.symm.trans (c.trans (d.trans r))

theorem opened (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (j : ℤ) (Q : Box) :
    FHG.PhiOnM Φ (flipBox j Q) .open_ [] ⟨v,back j l⟩ =
    FHG.PhiOnM Φ Q .open_ [] ⟨w,l⟩ := by
  simp only [FHG.PhiOnM]
  rw [← (flipSupport j).tsum_eq (fun X => if (flipBox j Q).inside X then
    Φ X ⟨v,back j l⟩ [] else 0)]
  exact tsum_congr fun X => by rw [flip_inside,p.potential hΦ ch]

theorem occupation_eq (j : ℤ) (Q : Box) :
    occupation (flipBox j Q) v (back j l) = occupation Q w l := by
  unfold occupation
  rw [flip_start, flip_end, ← intervalIntegral.integral_comp_sub_left]
  refine intervalIntegral.integral_congr_ae ?_
  have h : ∀ᵐ (t : ℝ), t ∉ (l.map Timed.t).toFinset := by
    rw [ae_iff]
    simpa using (l.map Timed.t).toFinset.finite_toSet.measure_zero (μ:=volume)
  filter_upwards [h] with t ht _
  have g : ∀ q ∈ l, q.t ≠ t := fun q hq e =>
    ht (List.mem_toFinset.2 (List.mem_map.2 ⟨q,hq,e⟩))
  rw [p.word j t g]
  rfl

theorem expo (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (j : ℤ) (Q : Box) (P : Params) :
    exponent P Φ (flipBox j Q) v (back j l) = exponent P Φ Q w l := by
  rw [exponent,exponent,p.occupation_eq,p.opened hΦ ch]

end PathOk
end Mirror
end FH.DT
#print axioms FH.DT.Mirror.PathOk.expo

