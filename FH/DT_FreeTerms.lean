/-
For the open parent use a local sum over all subsets of candidate observations. A nonempty term is allowed only for a genuine probe schedule. Empty terms still accommodate the fixed parent record.
-/
import FH.DT_ExamPressure
import FH.DT_Hot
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


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}

def legal (Q : Box) (π : List Timed) := ∀ w v, ∃ lam : Record,
  Unrestricted 16 Q lam ∧ lam.wlo = w ∧ lam.whi = v ∧ lam.timed = π

def ticks (Q : Box) (u : ℕ → ℝ) (l : ℕ) :=
  (Finset.range l).filter (fun j => Q.t0 ≤ u j ∧ u j ≤ Q.t1)

def bonus (τ : ℝ) (Q : Box) (T : Finset ℕ) := net τ * (Q.s^2 * T.card)

def offer (P : Params) (Φ : FHG.MPot) (τ : ℝ) (Q : Box) (π : List Timed)
    (u : ℕ → ℝ) (T : Finset ℕ) : Integrand :=
  if T = ∅ ∨ good τ Q π u T then
    fun M => er (Real.exp (bonus τ Q T)) * ∑' z, sampled P Φ Q π u T z M
  else fun _ => 0

def offers (P : Params) (Φ : FHG.MPot) (τ : ℝ) (Q : Box) (π : List Timed)
    (u : ℕ → ℝ) (l : ℕ) : Integrand := fun M =>
  ∑ T ∈ (ticks Q u l).powerset, offer P Φ τ Q π u T M

theorem offer_mm (h : FHGR.U.PotOkM P.ε₀ Φ) : MM (offer P Φ τ Q π u T) := by
  unfold offer
  split
  · intro n ev
    exact measurable_const.mul (Measurable.ennreal_tsum fun z =>
      (show MM (sampled P Φ Q π u T z) from sample_mm h) n ev)
  exact fun _ _ => measurable_const

theorem offers_mm (h : FHGR.U.PotOkM P.ε₀ Φ) : MM (offers P Φ τ Q π u l) := by
  intro n ev
  exact Finset.measurable_sum _ fun T _ => offer_mm h n ev

theorem empty_side (hs : FH.KQ.Sup z Φ) (hc : Cubic z m 16 q e)
    (r : PieceDomain m Q) (p : legal Q π) (x y : XR Q.sites) :
    observed z.P Φ Q π ∅ x y ≤ er (Real.exp (z.P.p*Q.vol + e*Q.s^(2+z.P.σ))) := by
  have a := hc (b:=0) r (by simp [FH.n3])
  simp only [show FH.n3 0 = 0 by simp [FH.n3], zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,zero_add] at a
  obtain ⟨lam,b,u,v,k⟩ := p (exw Q.sites x) (exw Q.sites y)
  have t := FH.K.up_iff.1 ((le_iSup₂ (f:=fun (a : Record) (_ : Unrestricted 16 Q a) =>
    logZ (Zfree z 0 .open_ Q a)) lam b).trans a)
  unfold Zfree Zcirc at t
  rw [hs.1,k,u,v] at t
  rw [vacant]
  exact t

end Free
end FH.DT
#print axioms FH.DT.Free.empty_side

