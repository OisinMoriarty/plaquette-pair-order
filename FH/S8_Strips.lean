/-
FH.S8_Strips. Partition a spatial rectangle into its inset
and four thin rectangles, with no shared sites.
-/
import FH.S8_Wrap
noncomputable section
namespace FH.S8
open FH

structure Margin (a : ℤ) (N : ℕ) (u : ℤ) (K : ℕ) (s b : ℝ) : Prop where
  lo : a+16 ≤ u
  hi : u+K+16 ≤ a+N
  mid : 2 ≤ K
  wide : (N:ℝ) ≤ 2*s
  left : ((u-a).toNat:ℝ) ≤ b
  right : ((a+N-(u+K)).toNat:ℝ) ≤ b

structure Inset (Q W : Box) (s b : ℝ) : Prop where
  x : Margin Q.x1 Q.L1 W.x1 W.L1 s b
  y : Margin Q.x2 Q.L2 W.x2 W.L2 s b
  lo : 16 ≤ W.t0-Q.t0
  hi : 16 ≤ Q.t1-W.t1
  left : W.t0-Q.t0 ≤ b
  right : Q.t1-W.t1 ≤ b
  len : 1 ≤ W.len
  dur : Q.len ≤ 2*s

def strip (Q W : Box) : Fin 4 → Box :=
  ![{W with x1:=Q.x1, x2:=Q.x2, L1:=(W.x1-Q.x1).toNat, L2:=Q.L2},
    {W with x1:=W.x1+W.L1, x2:=Q.x2, L1:=(Q.x1+Q.L1-(W.x1+W.L1)).toNat, L2:=Q.L2},
    {W with x2:=Q.x2, L2:=(W.x2-Q.x2).toNat},
    {W with x2:=W.x2+W.L2, L2:=(Q.x2+Q.L2-(W.x2+W.L2)).toNat}]

variable {Q W : Box} {s b : ℝ}

theorem strip_time (Q W : Box) (i : Fin 4) :
    (strip Q W i).t0 = W.t0 ∧ (strip Q W i).len = W.len := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem strip_class (i : Option (Fin 4)) :
    i = none ∨ i = some 0 ∨ i = some 1 ∨ i = some 2 ∨ i = some 3 := by
  cases i with
  | none => exact Or.inl rfl
  | some i => fin_cases i <;> simp

set_option maxHeartbeats 1000000 in
theorem Inset.sites (h : Inset Q W s b) : Sites Q (pair W (strip Q W)) := by
  have x0 := h.x.lo
  have x1 := h.x.hi
  have y0 := h.y.lo
  have y1 := h.y.hi
  constructor
  · intro i z hz
    rcases strip_class i with rfl|rfl|rfl|rfl|rfl <;>
      simp [pair,strip,Box.sites] at hz ⊢ <;> omega
  · intro z hz
    suffices z ∈ W.sites ∨ z ∈ (strip Q W 0).sites ∨ z ∈ (strip Q W 1).sites ∨
        z ∈ (strip Q W 2).sites ∨ z ∈ (strip Q W 3).sites by
      rcases this with a|a|a|a|a
      · exact ⟨none,a⟩
      · exact ⟨some 0,a⟩
      · exact ⟨some 1,a⟩
      · exact ⟨some 2,a⟩
      · exact ⟨some 3,a⟩
    simp [strip,Box.sites] at hz ⊢
    omega
  · intro i j z hi hj
    rcases strip_class i with rfl|rfl|rfl|rfl|rfl <;>
      rcases strip_class j with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp [pair,strip,Box.sites] at hi hj; omega)

#print axioms Inset.sites
end FH.S8
