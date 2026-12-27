/-
  The two time endpoints of each lateral strip yield a translation-independent error with total cost at most six actions per unit length.
-/
import FH.SH_UUnder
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

theorem blend_eq (ho : o ≠ 2) (H : Observer) : diff Z (blend H o) = soft H o := by
  funext fl p
  rw [soft_eq ho]
  simp only [diff_eval,Pi.sub_apply,slide_apply,blend,xy,Z,Prod.fst_add,Prod.snd_add,
    add_zero,Int.cast_add,Int.cast_one,add_sub_cancel_right,carry_sub]
  rfl

def bar (H : Observer) (o : Fin 3) (s t : ℝ) (b : ℕ) : Sheet :=
  slide (b•Z) (trigger false t H o) - trigger false s H o

def side (H : Observer) (o : Fin 3) (s t : ℝ) (a b : ℕ) : Sheet :=
  roll Y a (turn o (bar H o s t b))

def sideCost (H : Observer) (o : Fin 3) (a b : ℕ) : Sheet :=
  roll Y a (turn o (slide (b•Z) (layer H o) + layer H o))

theorem bar_err (ho : o ≠ 2) (H : Observer) (s t : ℝ) (b : ℕ) :
    bar H o s t b - roll Z b (soft H o) =
      slide (b•Z) (delta false t H o) - delta false s H o := by
  rw [←blend_eq ho,roll_diff,bar,delta,delta,map_sub]
  abel

theorem side_err (ho : o ≠ 2) (H : Observer) (hs : 0 ≤ s) (hs' : s < 2)
    (ht : 0 ≤ t) (ht' : t < 2) (a b : ℕ) :
    Under (side H o s t a b - plate a b (field H o).nx) (sideCost H o a b) := by
  have he : rot o Z = Z := by fin_cases o <;> first | rfl | contradiction
  have h₁ := ((under_layer false H o ht ht').tr (b•Z)).sub (under_layer false H o hs hs')
  rw [←bar_err ho] at h₁
  rw [side,plate,field]
  simp only [turn_roll,he]
  change Under (turn o (roll (rot o Y) a _) - turn o (roll (rot o Y) a _)) _
  unfold sideCost
  rw [turn_roll]
  have hx := (h₁.interval (rot o Y) a).turn o
  rw [map_sub] at hx
  exact hx

theorem side_tv (h : Honest μ H) (hm : Paid μ (massBound H) M) (o : Fin 3) (a b : ℕ) :
    Variation μ (sideCost H o a b) (a*(3*M+3*M)) := by
  have hv := layer_tv h hm o
  exact (((hv.tr _).add hv).turn o).interval _ _

#print axioms side_err
#print axioms side_tv
end FH.QG.SH.MF.Tr
