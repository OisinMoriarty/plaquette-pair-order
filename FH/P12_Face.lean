/- Comparison with the continuous-time broken wire flux. Sources are retained even at an exact tie. -/
import FH.P12_Layer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Layer

def fringePlus (H : Observer) (o : Fin 3) (a b : ℕ) :=
  plate a b (turn o (near H)) + fringe H o a b

theorem fringePlus_tv (h : Honest μ H) (hm : Paid μ (massBound H) M)
    (hn : Paid μ (fun fl => ((H.hist fl).M:ℝ)) V) (o : Fin 3) (R : Patch) :
    Variation μ (fringePlus H o R.a R.b) (R.r^2*(3*V) + 12*R.r*M) := by
  have tv := (((near_tv h hn).turn o).interval Z R.b).interval Y R.a
  refine Variation.add (fun S => (tv S).cost ?_) (fringe_tv h hm o R)
  have hp := hn.nn
  have hr := R.pos
  rw [sq,mul_assoc]
  exact mul_le_mul R.left (mul_le_mul_of_nonneg_right R.right (by positivity))
    (by positivity) hr.le

theorem real_face (h : Honest μ H) (hl : μ.live fl) (hi : Margin H.Q S o n a b)
    (hn : 0 < n) (hp : p ∈ S) (hs : 0 ≤ s) (hs' : s < 2) (ht : 0 ≤ t) (ht' : t < 2) :
    |face H o s t a b fl p - plate a b (field H o).nx fl p| ≤ fringePlus H o a b fl p := by
  have h₁ := (((bound H hs hs').turn o).interval Z b).interval Y a
  rw [face,fringePlus,fringe]
  split_ifs with ho
  · subst o
    have he : plate a b (turn 2 (level H s) - turn 2 (soft H 2)) fl p =
        plate a b (turn 2 (lateSrc H s) - turn 2 (adjacentFlow H s)) fl p :=
      plate_at (fun _ hj _ hk => level_eq h hl (apex hi hn hp hj hk) hs hs')
    simp only [plate,map_sub,Pi.sub_apply] at he
    change |plate a b (turn 2 (level H s)) fl p - plate a b (turn 2 (soft H 2)) fl p| ≤ _
    rw [plate,plate,he]
    exact (abs_sub _ _).trans (add_le_add (h₁ _ _) (rim_err H hs hs' a b fl p))
  · exact (side_err ho H hs hs' ht ht' a b fl p).trans
      (le_add_of_nonneg_left ((abs_nonneg _).trans (h₁ fl p)))

end Layer
#print axioms Layer.real_face
#print axioms Layer.fringePlus_tv
end FH.QG.SH.MF.Tr
