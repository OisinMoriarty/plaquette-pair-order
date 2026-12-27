/-
Reflection and reassembly transfer a doubled norm estimate down to one copy, with the logarithmic seam cost divided by two.
-/
import FH.DT_MirrorBox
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


theorem obs_eq {R : Finset Site} (eq : Q = B) (hq : Q.sites = R) (hb : B.sites = R)
    (P : Params) (Φ : FHG.MPot) (π : List Timed) :
    hq ▸ observed P Φ Q π ∅ = (hb ▸ observed P Φ B π ∅ : Op (XR R)) := by
  subst B
  subst R
  rfl

theorem compared (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (ch : Chron (fun Y h => Φ Y h []))
    (p : Side Q π) (u : (j:ℝ) = 2*Q.t0) (x y : XR Q.sites) :
    product (Transfer.adj (observed P Φ Q π ∅)) (observed P Φ Q π ∅) x y ≤
    scale (Temporal.cost (mid Q) P.ε₀) (observed P Φ (twice Q) (doubled j π) ∅) x y := by
  obtain ⟨k,l⟩ := halves j u
  obtain ⟨h,hj,h1,h2⟩ := splice p j u
  have d := glue_plain (mid Q) hΦ h.region hj x y
  have a : observed P Φ (first (twice Q) (mid Q)) (π.map (act j)) ∅ =
      observed P Φ (flipBox j Q) (π.map (act j)) ∅ :=
    obs_eq (R:=Q.sites) k rfl rfl _ _ _
  have b : observed P Φ (last (twice Q) (mid Q)) π ∅ = observed P Φ Q π ∅ :=
    obs_eq (R:=Q.sites) l rfl rfl _ _ _
  rw [h1,h2,a,b] at d
  refine le_trans ?_ d
  exact Finset.sum_le_sum fun z _ => mul_le_mul_right' (transpose hΦ ch p j z x) _

theorem half (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (ch : Chron (fun Y h => Φ Y h []))
    (p : Side Q π) (u : (j:ℝ) = 2*Q.t0)
    (k : Bound (observed P Φ (twice Q) (doubled j π) ∅) s)
    (e : Temporal.cost (mid Q) P.ε₀ + s ≤ 2*t) :
    Bound (observed P Φ Q π ∅) t :=
  by
    apply Transfer.halve
    let M : Op (XR Q.sites) := observed P Φ (twice Q) (doubled j π) ∅
    have r : Bound M s := k
    apply (r.scaled (Temporal.cost (mid Q) P.ε₀)).mono _ e
    intro x y
    exact compared hΦ ch p u x y

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.half

