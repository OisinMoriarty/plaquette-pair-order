/-
Periodic boxes are compared on the full cover. The witnesses for two
successive neighbour tests can be different period vectors.
-/
import FH.P84R_Exits
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {x y z : V3} {u v w ρ : ℝ} {L J : ℕ}
    {R : List FHG.Flag} {e : FHG.Flag}

abbrev Shift := ℤ × ℤ × ℤ
def move (L J : ℕ) (a : Shift) (x : V3) : V3 :=
  (x.1+(a.1:ℝ)*L,x.2.1+(a.2.1:ℝ)*L,x.2.2+(a.2.2:ℝ)*J)

theorem move_zero (L J x) : move L J 0 x = x := by simp [move]
theorem move_add (L J a b x) :
    move L J a (move L J b x) = move L J (a+b) x := by
  simp only [move,Prod.fst_add,Prod.snd_add,Int.cast_add]
  congr 1
  · ring
  congr 1 <;> ring

theorem move_box (L J a) :
    move L J a x ∈ Q3 (move L J a y) u ↔ x ∈ Q3 y u := by
  simp [Q3,move,add_sub_add_right_eq_sub]

theorem shifted_box (L J a y u) :
    FHG.shV L J a (FHG.Q3 y u) = Q3 (move L J a y) u := by
  ext x
  simp only [FHG.shV,FHG.Q3,Q3,move,Set.mem_setOf_eq]
  simp only [sub_sub,add_comm]

def Near (L J : ℕ) (x y : V3) (u : ℝ) : Prop :=
  ∃ a : Shift, x ∈ Q3 (move L J a y) u

namespace Near

theorem zero (k : x ∈ Q3 y u) : Near L J x y u := ⟨0,by rwa [move_zero]⟩
theorem refl (x : V3) (h : 0 ≤ u) : Near L J x x u :=
  zero (RiskF.center_mem3 _ h)

theorem symm (h : Near L J x y u) : Near L J y x u := by
  obtain ⟨a,h⟩ := h
  have q := (move_box L J (-a)).mpr (RiskF.spot_swap h)
  rw [move_add,neg_add_cancel,move_zero] at q
  exact ⟨_,q⟩

theorem trans (a : Near L J x y u) (b : Near L J y z v) (h : u+v ≤ w) :
    Near L J x z w := by
  obtain ⟨j,c⟩ := a
  obtain ⟨k,d⟩ := b
  have q := (move_box L J j).mpr d
  rw [move_add] at q
  exact ⟨j+k,RiskF.spot_add c q h⟩

theorem mono (a : Near L J x y u) (h : u ≤ v) : Near L J x y v := by
  obtain ⟨j,c⟩ := a
  exact ⟨j,RiskF.spot_mono h c⟩

theorem disjoint (a : ¬Near L J x y w) (h : u+v ≤ w) (m n : Shift) :
    Disjoint (Q3 (move L J m x) u) (Q3 (move L J n y) v) := by
  refine Set.disjoint_left.mpr fun p i j => a ?_
  have k := RiskF.spot_add (RiskF.spot_swap i) j h
  have q := (move_box L J (-m)).mpr k
  rw [move_add,move_add,neg_add_cancel,move_zero] at q
  exact ⟨_,q⟩

end Near

def Far (L J : ℕ) (R : List FHG.Flag) (x : V3) (u : ℝ) : Prop :=
  ∀ e ∈ R, ¬Near L J x e.x u

theorem Far.mono (a : Far L J R x v) (h : u ≤ v) : Far L J R x u :=
  fun e he j => a e he (j.mono h)

theorem Far.tail (a : Far L J (e::R) x u) : Far L J R x u :=
  fun g h => a g (List.mem_cons_of_mem _ h)

theorem Far.apart (a : Far L J R x v) (b : ¬Far L J R y u) (h : w+u ≤ v) :
    ¬ Near L J x y w := by
  intro m
  exact b (fun e he i => a e he (m.trans i h))

theorem Far.covered (b : ¬Far L J R y u) :
    ∃ e ∈ R, Near L J y e.x u := by
  unfold Far at b
  push_neg at b
  exact b

def Dom (L J : ℕ) (x : V3) :=
  0 ≤ x.1 ∧ x.1 < L ∧ 0 ≤ x.2.1 ∧ x.2.1 < L ∧ 0 ≤ x.2.2 ∧ x.2.2 < J

structure Retained (L J : ℕ) (ρ K : ℝ) (R : List FHG.Flag) : Prop where
  dom : ∀ e ∈ R, Dom L J e.x
  test : ∀ e ∈ R, e = fresh e.x e.r
  radius : ∀ e ∈ R, e.r ≤ ρ ∧ ρ < K*e.r
  apart : R.Pairwise fun e f => ¬ Near L J e.x f.x (30*ρ)

theorem Retained.empty (L J ρ K) : Retained L J ρ K [] :=
  ⟨by simp,by simp,by simp,by simp⟩

theorem Retained.add {K : ℝ} (a : Retained L J ρ K R) (f : Far L J R x (30*ρ))
    (d : Dom L J x) (i : v ≤ ρ) (j : ρ < K*v) :
    Retained L J ρ K (fresh x v :: R) := by
  refine ⟨?_,?_,?_,List.pairwise_cons.mpr ⟨f,a.apart⟩⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl|h
    · exact d
    exact a.dom _ h
  · intro e he
    rcases List.mem_cons.1 he with rfl|h
    · rfl
    exact a.test _ h
  intro e he
  rcases List.mem_cons.1 he with rfl|h
  · exact ⟨i,j⟩
  exact a.radius _ h

#print axioms Near.trans
#print axioms Near.disjoint
#print axioms Far.apart
#print axioms Retained.add
end FH.P84R
