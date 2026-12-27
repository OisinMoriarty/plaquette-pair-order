/-
C.13 on the supports away from boundary and pins. A prescribed unit on the support must be visible to the potential through a marker.
-/
import FH.RS16_Rate
import FH.HX_WZQ
import FH.RCB_Local
import FH.R6_Pref
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

structure Fits (X : Finset Cell) (marks : FHG.Marks) (w : Word)
    (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : Prop where
  run : ∃ v, FH.run (allActs pres ts ev) w = some v
  legal : ∃ R, ∀ i, (ev i).ok R
  clock : StrictMono ts
  fresh : ∀ i, ∀ a ∈ pres, ts i ≠ a.t
  visible : ∀ a ∈ pres, ∀ u ∈ a.us, (u.x,⌊a.t⌋) ∈ X → (u.x,a.t) ∈ marks

def Clean (X : Finset Cell) (H : History) (marks : FHG.Marks) : Prop :=
  ¬ FH.PA.pinIn X H ∧
    ∃ (pres : List Timed) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      H.acts = allActs pres ts ev ∧ Fits X marks H.w pres ts ev

def LocalBound (δ : ℝ) (B : Finset Cell → ℝ) : Prop :=
  (∀ X, 0 ≤ B X) ∧
  ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, B X ≤ δ

def Delta (δ : ℝ) (Φ Ψ : FHG.MPot) : Prop :=
  ∃ B, LocalBound δ B ∧ ∀ X H mk, Clean X H mk → |Φ X H mk - Ψ X H mk| ≤ B X

theorem Delta.symm (h : Delta δ Φ Ψ) : Delta δ Ψ Φ := by
  obtain ⟨B,q,r⟩ := h
  exact ⟨B,q,fun X H mk h => by rw [abs_sub_comm];exact r X H mk h⟩

theorem Delta.trans (h : Delta a Φ Ψ) (h' : Delta b Ψ Υ) : Delta (a+b) Φ Υ := by
  obtain ⟨B,⟨p,q⟩,r⟩ := h
  obtain ⟨C,⟨s,t⟩,v⟩ := h'
  refine ⟨fun X => B X + C X, ⟨fun X => add_nonneg (p X) (s X),?_⟩,?_⟩
  · intro z S m
    rw [Finset.sum_add_distrib]
    exact add_le_add (q _ _ m) (t _ _ m)
  intro X H mk g
  exact (abs_sub_le _ (Ψ X H mk) _).trans (add_le_add (r _ _ _ g) (v _ _ _ g))

theorem Delta.mono (h : Delta a Φ Ψ) (hab : a ≤ b) : Delta b Φ Ψ := by
  obtain ⟨B,⟨p,q⟩,r⟩ := h
  exact ⟨B,⟨p,fun z S m => (q z S m).trans hab⟩,r⟩

#print axioms Delta.trans
end FH.C13
