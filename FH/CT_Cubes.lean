import FH.CT_Closed
import FH.CT_Lists
import FH.CT_Bary
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}

open FH.CN

def AR (A : Tile d J L) (B : Tile e K L) (p p' : Point) : Prop :=
  A.Inside p ∧ p' = A.trans B p

def CR (A : Tile d J L) (B : Tile e K L) (Q Q' : Box) : Prop :=
  A.Inner Q ∧ cls' Q ⊆ A.W ∧ Q' = A.box B Q

lemma CR.cell {Q Q' : Box} (h : A.CR B Q Q') :
    cls' Q ⊆ A.W ∧ cls' Q' = (cls' Q).image (A.gate B).phi :=
  ⟨h.2.1,by rw [h.2.2,h.1.cls_map]⟩

lemma CR.symm {Q Q' : Box} (h : A.CR B Q Q') : B.CR A Q' Q := by
  refine ⟨h.2.2.symm ▸ h.1.shifted B,?_,?_⟩
  · rw [h.cell.2]; exact img_sub B h.2.1
  · rw [h.2.2,box_back]

lemma pm_mix (M : C.PM) (p : M.Pt) (R : ℝ) (n : ℕ) :
    M.trLaw p R n = Mix.law n (fun c => M.law c p R) := rfl

lemma pm_list (P : Params) (hor : Bool) (p : Point) (R : ℝ) (n : ℕ) :
    (pmC d J P hor).trLaw p R n = Trial.lists d J p R n := by
  rw [pm_mix]
  unfold Trial.lists
  rfl

theorem trials (P : Params) (hor : Bool) {p p' : Point} {R : ℝ} (a : A.AR B p p')
    (h₃ : 3000 ≤ R) (h : 200*R ≤ min (d:ℝ) J) (h' : 200*R ≤ min (e:ℝ) K)
    (s : Bl p (2*R) ⊆ A.W) (n : ℕ) :
    IsProbabilityMeasure ((pmC d J P hor).trLaw p R n) ∧
    TrC ((pmC d J P hor).trLaw p R n) ((pmC e K P hor).trLaw p' R n)
      (fun q q' => ∀ i, A.CR B (q.2 i).1 (q'.2 i).1 ∧
        cls' (d:=d) (J:=J) (q.2 i).1 ⊆ Bl p (2*R) ∧
        ∀ z ∈ Bl (d:=d) (J:=J) p (R/20), 0 < dep (q.2 i).1 z) := by
  obtain ⟨u,rfl⟩ := a
  rw [pm_list,pm_list]
  obtain ⟨pr,t⟩ := Trial.transported h₃ h h' (SY.translate (A.shift B) (A.t.off B.t)) p n
  change IsProbabilityMeasure (Trial.lists d J p R n) ∧ TrC (Trial.lists d J p R n)
    (Trial.lists e K ((SY.translate (A.shift B) (A.t.off B.t)).centre p) R n) _
  refine ⟨pr,t.mono ?_⟩
  intro q q' g i
  obtain ⟨tb,eq⟩ := g i
  obtain ⟨su,pd⟩ := trialC (d:=d) (J:=J) tb h₃
  refine ⟨⟨inner_trial u h₃ (ball_lim u s) tb,su.trans s,eq⟩,su,fun z hz => ?_⟩
  exact lt_of_lt_of_le (by linarith [tb.s1.1]) (pd z hz).2

end Tile
#print axioms Tile.trials
end FH.CT
