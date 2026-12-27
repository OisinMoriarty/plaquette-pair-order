/-
H.8(a). Physical primary family. An affine probe factor at every
letter, and the exponential of actual minus proxy occupation, including
failed labels. The witness is taken at any field before contraction.
-/
import FH.C86Z_Reference

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) {T E : Type} [Fintype T] [Fintype E]

variable (r : Readout J T) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (p : Coord T (Pl d) E → ℂ)

def primaryJ : FamJ (Coord T (Pl d) E) (init b ε P hor d J κ) :=
  ⟨fun a => ⟨fun γ G θ s => pathJ (ι := Fin θ.1.1.1)
    (((init b ε P hor d J κ).lab a).f γ G θ s (turn 1))
    (fun t x => r.read t (C86B.extra (b := b) (ε := ε) (P := P) (hor := hor)
      (d := d) (J := J) (κ := κ) ⟨a,θ⟩ x))
    (fun i => factor b ε hor d 0 (θ.1.1.2.1 i))
    (fun i => τ (θ.1.2 i) (θ.1.1.2.1 i)) p⟩⟩

theorem primary_proj : (primaryJ b ε P hor d J κ r τ 0).Proj 0 := by
  intro a γ G θ s
  simp only [primaryJ, zero_path]
  simpa only [turn_zero] using (entry_turn b ε P hor d J κ 0 a γ G θ s).symm

variable {b ε P hor d J κ}

theorem primary_law (w : T → ℂ) :
    FamLaw (profiles b ε P hor d J κ r) density w
      (primaryJ b ε P hor d J κ r τ p) (primaryJ b ε P hor d J κ r τ (translate density p w)) := by
  intro a
  refine ae_of_all _ fun θ => ?_
  by_cases h : ∃ ω G s y, ((init b ε P hor d J κ).lab a).f ω G θ s y ≠ 0
  · right
    have ha : Active (F₀ := (init b ε P hor d J κ)) ⟨a,θ⟩ := ⟨prim_nonempty b ε P hor d J κ a,h⟩
    exact ⟨_, Supports.single (profiles b ε P hor d J κ r).extra ha,
      fun γ G s => path_ward _ _ _ _ p w⟩
  · push_neg at h
    left
    intro γ G s
    simp only [primaryJ, h, path_zero, and_self]

#print axioms primary_proj
#print axioms primary_law
end FH.C86Z.Physical
