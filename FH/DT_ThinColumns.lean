/-
F.13 for the unobserved grid-aligned columns required by D.9. The face error is independent of the height. The volume correction is proportional to the height. An integer descent on an initial coarse upper bound avoids both a height induction and any limiting argument on matrices.
-/
import FH.DT_MirrorSlice
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}

open Partition
variable {m : ℕ} {z : State} {str q e A C d : ℝ}


variable {α : ℝ}

theorem coarse (hα : 0 ≤ α) (he : 0 ≤ P.ε₀) (hc : 0 ≤ C)
    (b : Bare P (fun Y h => Φ Y h []) C) :
    Cylinder P Φ m d α (C * (P.ε₀*(d^2*d) + (d+d)*d)) := by
  intro Q π r p
  have h : 0 ≤ d := zero_le_one.trans r.large
  rw [vacant]
  have u := b Q π p.fits
  refine u.mono (fun _ _ => le_rfl) ?_
  rw [r.vol,r.width,r.w2]
  refine add_le_add (le_add_of_nonneg_right (mul_nonneg hα Q.hlen.le)) ?_
  have t := r.dur
  gcongr

theorem improve (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (h₀ : 0 ≤ P.ε₀)
    (ch : Chron (fun Y h => Φ Y h [])) (hb : ExactCube P Φ m d (α*d))
    (a : Cylinder P Φ m d α C) :
    Cylinder P Φ m d α (480*d^2*P.ε₀ + 1) := by
  have descend (n : ℕ) : Cylinder P Φ m d α (480*d^2*P.ε₀ + 1 + n) →
      Cylinder P Φ m d α (480*d^2*P.ε₀ + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      exact ih (reflected hΦ h₀ ch hb u (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  obtain ⟨n,hn⟩ := exists_nat_gt C
  apply descend n
  intro Q π r p
  exact (a r p).mono (fun _ _ => le_rfl) (by linarith [mul_nonneg (sq_nonneg d) h₀])

def price (P : Params) (e d : ℝ) := (8*d^2 + e*d^(2+P.σ))/d

theorem price_nn (P : Params) (he : 0 ≤ e) (h : 0 ≤ d) : 0 ≤ price P e d := by
  unfold price
  positivity

theorem price_eq (P : Params) (e : ℝ) (h : 0 < d) : price P e d * d = 8*d^2 + e*d^(2+P.σ) :=
  div_mul_cancel₀ _ h.ne'

theorem thin_column (hs : FH.KQ.Sup z Φ) (hc : Cubic z m str q e)
    (h : 0 ≤ str) (he : 0 ≤ e) (h₀ : 0 ≤ z.P.ε₀) (ch : Chron z.Φ)
    (hC : 0 ≤ C) (b : Bare z.P z.Φ C) (r : Plate m d Q) (p : Wall Q π) :
    Bound (observed z.P Φ Q π ∅) (z.P.p*Q.vol + price z.P e d*Q.len + (480*d^2*z.P.ε₀ + 1)) := by
  rw [hs.1] at b ch
  have h1 := r.large
  have h2 : 0 ≤ d := by linarith
  have hx : ExactCube z.P Φ m d (8*d^2+e*d^(2+z.P.σ)) := exact_cube (d:=d) hs hc h
  rw [← price_eq z.P e (by linarith : 0 < d)] at hx
  exact improve hs.2 h₀ ch hx (coarse (price_nn _ he h2) h₀ hC b) r p

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.thin_column

