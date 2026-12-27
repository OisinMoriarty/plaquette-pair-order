import FH.CT_Gate
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Frame
variable {α : Type} {a : Frame S T} {x : S} {y : T} {l : S → α} {c : α}

def push (a : Frame S T) (c : α) (l : S → α) (y : T) : α :=
  if y ∈ a.Y then l (a.v y) else c

lemma push_on (c : α) (l : S → α) (hx : x ∈ a.X) : a.push c l (a.u x) = l x := by
  rw [push,if_pos (a.forth x hx),a.vu x hx]

lemma push_back (h : ∀ x ∉ a.X, l x = c) : a.rev.push c (a.push c l) = l := by
  funext x
  by_cases hx : x ∈ a.X
  · change (if x ∈ a.X then a.push c l (a.u x) else c) = l x
    rw [if_pos hx,push_on c l hx]
  · exact (if_neg hx).trans (h x hx).symm

lemma push_states {b : SBas D} {l : S → b.Λ} (h : ∀ x ∉ a.X, l x = b.lab .e) :
    States b a l (a.push (b.lab .e) l) :=
  ⟨fun _ hx => (push_on _ _ hx).symm,h,fun _ hy => if_neg hy⟩
end Frame


namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


def atom (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool)
    (w : (Ysy b ε hor d).V) : (Ysy b ε hor e).V :=
  (a.xy.letM w.1,a.xy.fr.push (b.lab .e) w.2.1,a.xy.fr.push (b.lab .e) w.2.2)

def disc (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool)
    (c : (Ysy b ε hor d).Disc) : (Ysy b ε hor e).Disc :=
  ⟨c.1,fun i => a.atom b ε hor (c.2.1 i), a.xy.fr.push none c.2.2⟩

def move (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool)
    (ω : (Ysy b ε hor d).Ω) : (Ysy b ε hor e).Ω :=
  ⟨a.disc b ε hor ω.1,fun i => ω.2 i + a.k⟩

lemma move_meas (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool) :
    Measurable (a.move b ε hor) := by
  refine meas_sigma fun c => ?_
  exact (FH.PC.mk_me (Ysy b ε hor e) (a.disc b ε hor c)).comp
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _)
end Gate

#print axioms Gate.move_meas
end FH.CT
