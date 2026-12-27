/-
A chronological reordering at distinct times is invisible to the concrete R6 prefix because it reads only words, occurrence predicates and pins. This is not inferred from PotOkM.rev.
-/
import FH.DT_TimeCompose
import FH.R6_Pref
import FH.R3_Pot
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

def Chron (V : Potential) : Prop :=
  ∀ Y h, h.acts.Pairwise (fun x y => x.t ≠ y.t) → V Y ⟨h.w,chron h.acts⟩ = V Y h

def ModelChron (M : FHG.Model) : Prop :=
  ∀ F q μ s, Chron (fun Y h => FHG.Pref M F q μ s Y h [])

theorem word_perm (p : h.acts.Perm h'.acts) (e : h.w = h'.w)
    (n : h.acts.Pairwise fun x y => x.t ≠ y.t) (t : ℝ) :
    wordAt h.w h.acts t = wordAt h'.w h'.acts t := by
  let A := h.acts.filter fun q => decide (q.t ≤ t)
  let B := h'.acts.filter fun q => decide (q.t ≤ t)
  have r : (chron A).Perm B := (chron_perm _).trans (p.filter _)
  have d : A.Pairwise (fun x y => x.t ≠ y.t) := List.Pairwise.filter _ n
  have f : (chron A).Pairwise (fun x y => x.t ≠ y.t) :=
    (chron_perm _).symm.pairwise d fun u => u.symm
  have k := FH.R3.chron_eq r (((chron_le _).and f).imp fun ⟨u,v⟩ => lt_of_le_of_ne u v)
  change (run (chron A) h.w).getD h.w = (run (chron B) h'.w).getD h'.w
  rw [k,e]

open FH.PB FH.PA
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem visible (p : h.acts.Perm h'.acts) (e : h.w = h'.w)
    (n : h.acts.Pairwise fun x y => x.t ≠ y.t) (X : Finset Cell) :
    (Shw X h : HB d J → Prop) = Shw X h' := by
  have e1 : seen d X h = seen d X h' := by
    funext t v
    simp only [seen,p.mem_iff]
  have e2 : seenP X h = seenP X h' := by
    funext t
    simp only [seenP,p.mem_iff]
  have e3 : (Occ X h : ℝ → Ac d → Prop) = Occ X h' := by
    have u : (isEv X h : ℝ → EvT d → Prop) = isEv X h' := by unfold isEv; rw [e1,e2]
    funext t a
    cases a <;> simp only [Occ,u,e1]
  funext ω
  unfold Shw
  rw [e3]
  exact propext (forall₂_congr fun z hz => forall₂_congr fun t ht => by rw [word_perm p e n t])

theorem shifted (n : h.acts.Pairwise fun x y => x.t ≠ y.t)
    (a : Site) (j : ℤ) (X : Finset Cell) :
    (Shw X ((History.mk h.w (chron h.acts)).shift a j) : HB d J → Prop) =
      Shw X (h.shift a j) := by
  apply Eq.symm
  apply visible
  · exact (chron_perm _).symm.map _
  · rfl
  · simp only [History.shift,List.pairwise_map,ne_eq,add_left_inj]
    exact n

theorem prefix_order {D : FH.HI.Local} {b : SBas D} {cst : CstF}
    {F : FHG.Fix3} {q : FHG.Par} {μ m : ℝ} {k : ℕ} {y : FHG.Fld} {g : ℝ} :
    Chron (fun Y h => FH.R6.prefB D b cst F q μ m k y g Y h []) := by
  intro Y h n
  have p : pinIn Y ⟨h.w,chron h.acts⟩ ↔ pinIn Y h := by
    simp only [pinIn,(chron_perm h.acts).mem_iff]
  simp only [FH.R6.prefB,FH.R6.prefTB]
  rw [shifted n]
  exact if_congr (and_congr Iff.rfl p) rfl rfl

theorem model (D : FH.HI.Local) (b : SBas D) (cst : CstF) :
    ModelChron (FH.P.modelP D (FH.R6.prefB D b cst)) :=
  fun _ _ _ _ => prefix_order

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.model

