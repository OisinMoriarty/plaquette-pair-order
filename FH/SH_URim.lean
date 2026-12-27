/-
  After summing over a temporal patch, all interior lateral changes cancel, leaving four boundary strips.
-/
import FH.SH_UTemporal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

theorem turn_diff (o : Fin 3) (x : Pos) (f : Sheet) :
    turn o (diff x f) = diff (rot o x) (turn o f) := by
  funext fl p
  simp only [diff_eval,turn,Pi.sub_apply,slide_apply,rot_add,rot_rot]

def rim (H : Observer) (s : ℝ) (a b : ℕ) := plate a b (turn 2 (adjacentFlow H s))

def rimCost (H : Observer) (a b : ℕ) :=
  let fx := turn 2 (layer H 0)
  let fy := turn 2 (layer H 1)
  roll Y a (slide (b•Z) fx + fx) + roll Z b (slide (a•Y) fy + fy)

theorem rim_eq (H : Observer) (s : ℝ) (a b : ℕ) :
    rim H s a b =
      let fx := turn 2 (delta true s H 0)
      let fy := turn 2 (delta true s H 1)
      roll Y a (slide (b•Z) fx - fx) + roll Z b (slide (a•Y) fy - fy) := by
  have he : turn 2 (adjacentFlow H s) =
      turn 2 (diff X (delta true s H 0)) + turn 2 (diff Y (delta true s H 1)) := rfl
  rw [rim,plate,he,turn_diff,turn_diff,show rot 2 X = Z from rfl,
    show rot 2 Y = Y from rfl,map_add,map_add,roll_diff,roll_comm Y Z _ _ (diff Y _),roll_diff]

theorem rim_err (H : Observer) (hs : 0 ≤ s) (hu : s < 2) (a b : ℕ) :
    Under (rim H s a b) (rimCost H a b) := by
  have hx := (under_layer true H 0 hs hu).turn 2
  have hy := (under_layer true H 1 hs hu).turn 2
  rw [rim_eq]
  exact (((hx.tr _).sub hx).interval _ _).add (((hy.tr _).sub hy).interval _ _)

theorem rim_tv (h : Honest μ H) (hm : Paid μ (massBound H) M) (a b : ℕ) :
    Variation μ (rimCost H a b) (a*(3*M+3*M)+b*(3*M+3*M)) := by
  have hx := (layer_tv h hm 0).turn 2
  have hy := (layer_tv h hm 1).turn 2
  exact (((hx.tr _).add hx).interval _ _).add (((hy.tr _).add hy).interval _ _)

theorem apex (hi : Margin Q S o n a b) (hn : 0 < n) (hp : p ∈ S)
    {j k : ℕ} (hj : j < a) (hk : k < b) :
    Interior Q (rot o (p + j•Y + k•Z)) := by
  have he := hi p hp 0 hn j (by omega) k (by omega)
  simpa only [at3,zero_smul,zero_add,add_assoc] using he

theorem plate_at (hf : ∀ j < a, ∀ k < b, f fl (p+j•Y+k•Z) = g fl (p+j•Y+k•Z)) :
    plate a b f fl p = plate a b g fl p := by
  simp only [plate,roll_apply]
  exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
    hf _ (Finset.mem_range.mp hj) _ (Finset.mem_range.mp hk)

#print axioms rim_err
#print axioms rim_tv
#print axioms apex
end FH.QG.SH.MF.Tr
