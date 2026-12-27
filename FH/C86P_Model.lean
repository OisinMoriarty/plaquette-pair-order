/-
Apply all stages to the torus pmC. The pathwise identity holds on one set
of full measure simultaneously for all observed times and space rows.
-/
import FH.C86P_Integrals
import FH.C86P_Word

open MeasureTheory Filter FH.C FH.PA FH.PB FH.R6 FH.HI
noncomputable section
namespace FH.C86P.Physical
open Cube Classical

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ} {h₂ : 2 ≤ d} {k : ℕ}
  {c : Cst} {R₀ : ℝ} {m : ℕ}
local notation "𝕄" => pmC d J P hor
local notation "𝔽" => famC (F0B b ε P hor d J κ 0)
local notation "ℍ" => micro d J P hor k
local notation "ℤ₀" => init b ε P hor d J κ h₂ k

theorem through (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) : Through c R₀ ℍ ℤ₀ Link.fst Link.snd m := by
  intro j hj
  obtain ⟨hjF,hjU⟩ := stage_finite (finiteStart b ε P hor d J κ) c R₀ j
  have hm := run_marked c R₀ ℍ ℤ₀ (startMarked b ε P hor d J κ h₂ k hD c R₀)
    (J := j) (fun i hi => (hr i (hi.trans hj)).contained)
  exact side hk j (agrees b ε P hor d J κ h₂ k hD c R₀ j).1 hm hjF (hr j hj) (ht j hj)

theorem conserves (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) (γ : (𝕄).Hist) (G : ML 𝕄) :
    Conserves Link.fst Link.snd (correction (Cube.run c R₀ ℍ ℤ₀ m).old γ G) := by
  haveI := (stage_finite (finiteStart b ε P hor d J κ) c R₀ m).2
  exact run_conserves c R₀ ℍ ℤ₀ _ _ (through hD hk hr ht) γ G (First.summableAt_finite _)

theorem on_conserves (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) (X : Finset (𝕄).Cell) (γ : (𝕄).Hist) (G : ML 𝕄) :
    Conserves Link.fst Link.snd (((Cube.run c R₀ ℍ ℤ₀ m).old.on X γ G).dir) := by
  haveI := (stage_finite (finiteStart b ε P hor d J κ) c R₀ m).2
  exact run_on_conserves c R₀ ℍ ℤ₀ _ _ (through hD hk hr ht) X γ G (First.summableAt_finite _)

variable (b ε P hor d J κ h₂ k c R₀ m) in
def total (γ : HB d J) : Kernels (HI.Site d) (Link d) :=
  frame γ.1 k + correction (Cube.run c R₀ ℍ ℤ₀ m).old γ ∅

local notation "Ψ" => total b ε P hor d J κ h₂ k c R₀ m

theorem interval (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) (γ : HB d J) (hγ : Live P J γ.1) :
    Conserves Link.fst Link.snd (Ψ γ) :=
  (frame_conserves h₂ γ.2 hγ k).add (conserves hD hk hr ht γ ∅)

theorem common (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) {ν : Measure (HB d J)} (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ ∂ν, Conserves Link.fst Link.snd (Ψ γ) := by
  filter_upwards [live_tilt P hν] with γ hγ
  exact interval hD hk hr ht γ hγ

open FH.Q84M

/-- Pointwise choice of representatives on a single almost-sure set.
Only the actual B and C fields of the Path enter. -/
theorem simultaneous (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) {Q : HR.Path d} (read : Q.Ω → HB d J)
    (hν : Measure.QuasiMeasurePreserving read Q.ℙ (muB P J 0 ∅))
    (hc : ∀ᵐ ω ∂Q.ℙ, SameCell (Ψ (read ω)) (cell Q k ω)) : Simultaneous Q k := by
  apply simultaneous_of_conserves
  filter_upwards [hν.ae (live_mu P),hc] with ω hω he
  exact (interval hD hk hr ht (read ω) hω).congr he

theorem timeInput (hD : D.Good) (hk : k < J) (hr : Cube.Regular c R₀ 𝔽 m)
    (ht : Samples c R₀ ℍ ℤ₀ m) {Q : HR.Path d} (read : Q.Ω → HB d J)
    (hν : Measure.QuasiMeasurePreserving read Q.ℙ (muB P J 0 ∅))
    (hc : ∀ᵐ ω ∂Q.ℙ, SameCell (Ψ (read ω)) (cell Q k ω)) : TimeInput Q k :=
  Or.inl (simultaneous hD hk hr ht read hν hc)

#print axioms through
#print axioms conserves
#print axioms on_conserves
#print axioms interval
#print axioms common
#print axioms simultaneous
#print axioms timeInput
end FH.C86P.Physical

