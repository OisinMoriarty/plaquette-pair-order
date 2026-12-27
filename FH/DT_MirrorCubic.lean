/-
The available aligned-cube pressure estimate bounds the norm of an unobserved transfer at zero field.
-/
import FH.DT_MirrorPlate
import FH.DT_Supply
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


def Cylinder (P : Params) (Φ : FHG.MPot) (m : ℕ) (d α A : ℝ) : Prop :=
  ∀ {Q π}, Plate m d Q → Wall Q π → Bound (observed P Φ Q π ∅) (P.p*Q.vol + α*Q.len + A)

def ExactCube (P : Params) (Φ : FHG.MPot) (m : ℕ) (d A : ℝ) : Prop :=
  ∀ {Q π}, Plate m d Q → Q.len = d → Wall Q π → Bound (observed P Φ Q π ∅) (P.p*Q.vol + A)

theorem power (R : Finset Site) : (Fintype.card (XR R):ℝ) ≤ Real.exp (4*(R.card:ℝ)) := by
  rw [mul_comm,Real.exp_nat_mul,Fintype.card_fun,Fintype.card_coe,show Fintype.card Letter = 4 from rfl]
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (4:ℝ)]) _

theorem volume_prescribed (hs : FH.KQ.Sup z Φ) (hc : Cubic z m str q e) (h : 0 ≤ str)
    (r : PieceDomain m Q) (p : Wall Q π) (x y : XR Q.sites) :
    observed z.P Φ Q π ∅ x y ≤ er (Real.exp (z.P.p*Q.vol + e*Q.s^(2+z.P.σ))) := by
  have a := hc (b:=0) r (by simp [FH.n3])
  simp only [show FH.n3 0 = 0 by simp [FH.n3], zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,zero_add] at a
  let lam := record π (exw Q.sites x) (exw Q.sites y)
  have u : Unrestricted str Q lam := p.unrestricted h _ _
  have t := FH.K.up_iff.1 ((le_iSup₂ (f:=fun (a : Record) (_ : Unrestricted str Q a) =>
    logZ (Zfree z 0 .open_ Q a)) lam u).trans a)
  unfold Zfree Zcirc at t
  rw [hs.1,show lam.timed = π from p.realise _ _] at t
  rw [vacant]
  exact t

theorem exact_cube (hs : FH.KQ.Sup z Φ) (hc : Cubic z m str q e) (h : 0 ≤ str) :
    ExactCube z.P Φ m d (8*d^2+e*d^(2+z.P.σ)) := by
  intro Q π r eq p
  have a := by_card (M:=observed z.P Φ Q π ∅) (volume_prescribed hs hc h (r.domain eq) p)
    (power Q.sites)
  rw [r.sites,r.side] at a
  exact a.mono (fun _ _ => le_rfl) (by linarith)

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.exact_cube

