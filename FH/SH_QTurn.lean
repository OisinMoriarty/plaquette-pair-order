/-
  Permute the chosen positive normal into the first coordinate. The other two coordinates may be in either order.
-/
import FH.SH_QFraction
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

def rot (o : Fin 3) (p : Pos) : Pos :=
  if o = 0 then p else if o = 1 then (p.2.1,p.1,p.2.2) else (p.2.2,p.2.1,p.1)

def turn (o : Fin 3) (f : Sheet) : Sheet := fun fl p => f fl (rot o p)

theorem rot_rot (o : Fin 3) (p : Pos) : rot o (rot o p) = p := by
  fin_cases o <;> rfl

theorem rot_inj (o : Fin 3) : Function.Injective (rot o) :=
  (show Function.LeftInverse (rot o) (rot o) from rot_rot o).injective

theorem rot_add (o : Fin 3) (p q : Pos) : rot o (p+q) = rot o p + rot o q := by
  fin_cases o <;> rfl

theorem rot_smul (o : Fin 3) (i : ℕ) (p : Pos) : rot o (i•p) = i • rot o p := by
  fin_cases o <;> rfl

theorem turn_roll (o : Fin 3) (x : Pos) (n : ℕ) (f : Sheet) :
    roll x n (turn o f) = turn o (roll (rot o x) n f) := by
  funext fl p
  simp only [roll_apply,turn,rot_add,rot_smul]

theorem Energy.turns (h : Energy μ (S.image (rot o)) f V C) :
    Energy μ S (turn o f) V C := by
  intro z
  have t := h (rot o z)
  simp only [Finset.sum_image (rot_inj o).injOn] at t
  simpa only [turn,rot_add] using t

theorem Small.turns (h : Small μ (S.image (rot o)) f r A B σ) :
    Small μ S (turn o f) r A B σ := by
  intro n hn hr d a b hd ha hb
  simp only [plate,turn_roll]
  fin_cases o
  · exact (h n hn hr d a b hd ha hb).turns
  · change Energy _ _ (turn 1 (roll Y d (roll X a (roll Z b f)))) _ _
    rw [roll_comm Y X]
    exact (h n hn hr a d b ha hd hb).turns
  · change Energy _ _ (turn 2 (roll Z d (roll Y a (roll X b f)))) _ _
    rw [roll_comm Y X,roll_comm Z X,roll_comm Z Y]
    exact (h n hn hr b a d hb ha hd).turns

def tangentY (o : Fin 3) : Fin 3 := if o = 1 then 0 else 1
def tangentZ (o : Fin 3) : Fin 3 := if o = 2 then 0 else 2

def field (H : Observer) (o : Fin 3) : Field :=
  ⟨turn o (soft H o),turn o (soft H (tangentY o)),turn o (soft H (tangentZ o))⟩

theorem Quotes.soft (h : Quotes μ H S r α ε C A B σ) (hg : FH.GraphOk H.Q H.G)
    (hf : ∀ fl, μ.live fl → good H fl) (hm : Paid μ (massBound H) M) (o : Fin 3) :
    Small μ S (soft H o) r (2*(factor C ε*A)) (2*(factor C ε*B)+16*M) σ := by
  unfold Tr.soft
  split
  · have h₀ := factor_pos h.price h.tilts.pos
    have h₁ := zero_le_one.trans h.base
    have h₂ := (Nat.cast_nonneg _).trans h.size
    have h₃ := hm.nn
    exact ((h.hard o).shift _).cost
      (by linarith [mul_nonneg h₀.le h₁]) (by linarith [mul_nonneg h₀.le h₂])
  · exact (h.hard o).time h.pos.le (fraction_tv hg hf hm o)

theorem Quotes.inputs (h : Quotes μ H (S.image (rot o)) r α ε C A B σ)
    (hg : FH.GraphOk H.Q H.G) (hf : ∀ fl, μ.live fl → good H fl) (hm : Paid μ (massBound H) M) :
    Inputs μ S (field H o) r (2*(factor C ε*A)) (2*(factor C ε*B)+16*M) σ := by
  have h₀ := factor_pos h.price h.tilts.pos
  have h₁ := zero_le_one.trans h.base
  have h₂ := (Nat.cast_nonneg _).trans h.size
  have h₃ := hm.nn
  exact ⟨h.pos,h.upper,by positivity,by positivity,
    (h.soft hg hf hm o).turns,(h.soft hg hf hm _).turns,(h.soft hg hf hm _).turns⟩

#print axioms Quotes.inputs
end FH.QG.SH.MF.Tr
