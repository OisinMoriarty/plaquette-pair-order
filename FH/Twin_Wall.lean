/-
The wall cannot see the two bonds, and the conditional unmarked mass
is at least one. The empty interior filling gives this lower bound.
-/
import FH.Twin_Closed
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Twin
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}

variable (B : Patch d) (C : Clock J)
open Patch

def Outside (Q : Box) (B : Patch d) := ∀ r l, ¬ inS Q (B.p r l)

def record (Q : Box) := extC (J:=J) Q (path B C) ∅

theorem realized (V : CbB d J) (P : Params) (hor : Bool) :
    FH.R6.CN.Realized (pmC d J P hor) V (record B C V.1) :=
  ⟨hist B C,∅,rfl⟩

omit [NeZero J] in
theorem away (h : Outside Q B) {a} (ha : a ∈ acs (path B C)) {v} (hv : v ∈ uo a.2) :
    ¬ inS Q v.1 := by
  obtain ⟨r,f,rfl⟩ := (acts B C).1 ha
  obtain ⟨l,rfl⟩ := B.extract hv
  exact h r l

omit [NeZero J] in
theorem away_at (h : Outside Q B) {x} (hx : inS Q x) (i) :
    ¬ At (path B C) x i := by
  intro a
  obtain ⟨r,l,_,rfl,_⟩ := at_time B C i a
  exact h r l hx

omit [NeZero J] in
theorem empty (h : Outside Q B) {x} (hx : inS Q x) : α B x = .e := by
  apply if_neg
  rintro ⟨r,l,rfl⟩
  exact h r l hx

theorem wall (h : Outside Q B) : rcB Q (record B C Q) = Outer.blank := by
  have w0 : (record B C Q).1 = fun _ => .e := by
    funext x
    change (if inS Q x then vl _ _ _ else _) = _
    split
    · rename_i hx
      rw [vl_none (fun i _ => away_at B C h hx i)]
      exact empty B h hx
    · rfl
  have w1 : (record B C Q).2.1 = fun _ => .e := by
    funext x
    change (if inS Q x then vm _ _ _ else _) = _
    split
    · rename_i hx
      rw [vm_none (fun i _ => away_at B C h hx i)]
      exact empty B h hx
    · rfl
  unfold rcB recT Outer.blank
  dsimp only
  rw [w0,w1]
  congr 1
  · simp
  · simp
  · apply List.flatMap_eq_nil_iff.2
    intro a ha
    have hx := (ext_acs (e:=record B C Q) (Q:=Q) (G:=∅) (ω:=path B C) rfl).1 ha
    split
    · refine List.flatMap_eq_nil_iff.2 fun u hu => ?_
      have hS := away B C h hx.1 hu
      have hz : (Q.sites.toList.filter fun z => decide (tp d z = u.1)) = [] :=
        List.filter_eq_nil_iff.2 fun z hz h' =>
          hS ((inS_iff Q _).2 ⟨z,Finset.mem_toList.1 hz,of_decide_eq_true h'⟩)
      rw [hz]; rfl
    · rfl

theorem admitted (h : Outside Q B) (hs : Screened P (FHG.Hof g) Q.s)
    (ht : ∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) (h0 : 0 ≤ Q.s) :
    adC P g Q (record B C Q) := by
  refine ⟨Rok_ext _ (hist B C) _,by simp [plB,record,extC],?_⟩
  rw [wall B C h]; exact Outer.screened hs ht h0

theorem mass (V : CbB d J) (h : Outside V.1 B) (ha : adC P g V.1 (record B C V.1)) :
    1 ≤ kerC P g V.1 ∅ (record B C V.1) Set.univ := by
  rw [← Bridge.unmarked_mass ha (realized B C V P true),wall B C h]
  exact Outer.one
end FH.RiskH.Twin
#print axioms FH.RiskH.Twin.admitted
#print axioms FH.RiskH.Twin.mass
