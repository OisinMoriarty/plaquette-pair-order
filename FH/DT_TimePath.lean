/-
The occupational integral splits exactly, and only the cell boundary term is lost at a temporal seam.
-/
import FH.DT_TimeBox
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

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}


structure Path (s : ℝ) (l l' : List Timed) (w u v : Word) : Prop where
  first_order : So' Timed.t l
  last_order : So' Timed.t l'
  first_time : ∀ q ∈ l, q.t < s
  last_time : ∀ q ∈ l', s < q.t
  first_run : run l w = some u
  last_run : run l' u = some v

namespace Path
variable (p : Path s l l' w u v)
include p

theorem wordL (ht : t ≤ s) : wordAt w (l ++ l') t = wordAt w l t :=
  early_run p.first_order p.last_time ht

theorem wordR (ht : s ≤ t) : wordAt w (l ++ l') t = wordAt u l' t :=
  late_run p.first_order p.last_time p.last_order p.first_time ht p.first_run p.last_run

theorem word : wordAt w (l ++ l') s = u := by
  rw [p.wordR le_rfl]
  have z : (l'.filter fun q => decide (q.t ≤ s)) = [] := List.filter_eq_nil_iff.2
    (fun q hq k => (p.last_time q hq).not_ge (of_decide_eq_true k))
  simp [wordAt,z,chron,run]

theorem agreeL (b : Interior Q s) {Y : Finset Cell} (hY : Str (first Q b) Y) :
    AgreeOn Y ⟨w,l++l'⟩ ⟨w,l⟩ := by
  intro z hz
  have u (t) (ht : t ∈ cellTime z.2) : t < s := (hY z hz).2 t ht |>.2.trans_eq (first_end b)
  refine ⟨fun t ht => congrFun (p.wordL (u t ht).le) _,?_⟩
  have e : (l'.filter fun a => a.t ∈ cellTime z.2 ∧ ∃ x ∈ a.us, x.x = z.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha h => ?_
    exact (p.last_time a ha).not_ge (u _ (of_decide_eq_true h).1).le
  simp only [List.filter_append,e,List.append_nil]

theorem agreeR (b : Interior Q s) {Y : Finset Cell} (hY : Str (last Q b) Y) :
    AgreeOn Y ⟨w,l++l'⟩ ⟨u,l'⟩ := by
  intro z hz
  have a (t) (ht : t ∈ cellTime z.2) : s < t := ((hY z hz).2 t ht).1
  refine ⟨fun t ht => congrFun (p.wordR (a t ht).le) _,?_⟩
  have e : (l.filter fun q => q.t ∈ cellTime z.2 ∧ ∃ x ∈ q.us, x.x = z.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun q hq h => ?_
    exact (p.first_time q hq).not_ge (a _ (of_decide_eq_true h).1).le
  simp only [List.filter_append,e,List.nil_append]

theorem occupation_sum (b : Interior Q s) :
    occupation Q w (l++l') = occupation (first Q b) w l + occupation (last Q b) u l' := by
  have e := occ_split (divide b) w (l++l')
    (u:=fun k => if k then w else u) (l':=fun k => if k then l else l') (by
      intro k _ x _ t h g
      cases k
      · exact congrFun (p.wordR (show s ≤ t from h.le)).symm _
      · exact congrFun (p.wordL (g.le.trans (first_end b).le)).symm _)
  rw [Fintype.sum_bool] at e
  exact e

theorem potential_sum (b : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ) :
    |FHG.PhiOnM Φ Q .open_ [] ⟨w,l++l'⟩ -
      (FHG.PhiOnM Φ (first Q b) .open_ [] ⟨w,l⟩ +
        FHG.PhiOnM Φ (last Q b) .open_ [] ⟨u,l'⟩)| ≤ cost b P.ε₀ := by
  have e := phi_cut (divide b) hΦ (e:=.open_) (h:=⟨w,l++l'⟩)
    (h':=fun k => if k then ⟨w,l⟩ else ⟨u,l'⟩) (by
      intro k _ Y h
      cases k
      · exact p.agreeR b h
      · exact p.agreeL b h)
    (fun _ _ _ _ => ⟨fun _ _ => rfl,rfl⟩) (fun _ _ => rfl)
  rw [Fintype.sum_bool,Fintype.sum_bool,Nat.cast_add,← mul_assoc] at e
  exact e

end Path
end Temporal
end FH.DT
#print axioms FH.DT.Temporal.Path.occupation_sum
#print axioms FH.DT.Temporal.Path.potential_sum

