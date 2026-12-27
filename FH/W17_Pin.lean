/-
W17_Pin. The slopes of the combined family vanish on the pin letters (`W14.Chan.PinFree`). For z this needs no
new definition: at a nonzero entry the current of a letter with a source is 0, so `zvp = zve`.
-/
import FH.W17_Use
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d : ℕ} [NeZero d]

theorem flow_pin (hD : D.Good) (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (i : Link d) (h : Lt.src v.1 ≠ 0) :
    FH.C86F.Physical.flowJ b ε hor h₂ v i = 0 := by
  unfold FH.C86F.Physical.flowJ
  split_ifs with s
  · rfl
  · change C86F.current b v.1 v.2.2 v.2.1 (lkB d h₂ i) = 0
    rw [C86F.current_source hD h s]; rfl

theorem zvp_eq (hD : D.Good) (h₂ : 2 ≤ d) : zvp (b := b) (ε := ε) (hor := hor) h₂ = zve h₂ := by
  funext v i
  unfold zvp
  split_ifs with h
  · unfold zve; rw [flow_pin hD h₂ v i h]; simp
  · rfl

theorem pin3 (hD : D.Good) (h₂ : 2 ≤ d) : PinFree (b := b) (ε := ε) (hor := hor) (d := d) (ve3 b ε hor d h₂) := by
  rintro s v ⟨ch, i⟩ h
  fin_cases ch
  · exact (ve_a h₂ s v i).trans (pin_a h₂ s v i h)
  · refine (ve_z h₂ s v i).trans ?_
    rw [← zvp_eq hD h₂]; exact pin_z h₂ s v i h
  · exact ve_l h₂ s v i

/-- the same after a cut into bins -/
theorem pin3_cut (hD : D.Good) (h₂ : 2 ≤ d) {m : ℕ} (I : Fin m → Set ℝ) :
    PinFree (b := b) (ε := ε) (hor := hor) (d := d) (FH.Q84.Need.cutV b ε hor d (ve3 b ε hor d h₂) I) := by
  intro s v e h
  unfold FH.Q84.Need.cutV
  rw [pin3 hD h₂ s v e.2 h, ite_self]
#print axioms zvp_eq
#print axioms pin3
#print axioms pin3_cut
end FH.W17
