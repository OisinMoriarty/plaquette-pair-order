/-
The bare F.4 generator bound in transfer form. Positivity is retained by using the explicit product of semigroups.
-/
import FH.DT_BondEnergy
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

namespace Transfer
open Classical FH.F4
variable {X : Type} [Fintype X] [DecidableEq X] {M N T : Op X} {a b c : ℝ} {f g : Eu X}

open Probe
variable {P : Params} {Q : Box} {π : List Timed} {Ψ : History → ℝ} {E : Finset Site} {K Λ : ℝ}

def Fits (Q : Box) (π : List Timed) : Prop :=
  ∀ q ∈ π, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1

theorem bare (hp : Fits Q π) (hK : ∀ h, Ψ h ≤ K) (hΛ : Fm P 0 0 Q.sites Λ) :
    Bound (raw P Ψ Q π) (K+Λ*Q.len) := by
  obtain ⟨L,hL⟩ := FF_lin (R:=Q.sites) (vE P 0 Q.sites) (kE P 0 0 Q.sites)
    (b:=Q.t1) (chron π) Q.t0
  have l : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have ok : ∀ q ∈ chron π, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 :=
    fun q hq => hp q ((R4.chron_perm _).mem_iff.1 hq)
  refine by_map (Real.exp K • L) ?_ ?_ ?_
  · intro f hf x
    change 0 ≤ Real.exp K * L f x
    rw [← hL]
    exact mul_nonneg (Real.exp_pos _).le (FF_nn _ _ (kE_nn le_rfl 0 Q.sites) hf
      (chron π) _ (R4.chron_le _) (fun q hq => (ok q hq).2) l x)
  · rw [Real.exp_add,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound L
      (Real.exp_pos _).le (fun f => ?_)) (Real.exp_pos _).le
    rw [← hL,show Q.len = Q.t1-Q.t0 by unfold Box.t1; ring]
    exact FF_norm _ _ hΛ f (chron π) Q.t0 (R4.chron_le _)
      (fun q hq => ⟨(ok q hq).2.1,(ok q hq).2.2,(ok q hq).1⟩) l
  · intro x y
    have p := kernel_FF (P:=P) (g:=0) (b:=0) (Ψ:=Ψ) (Q:=Q)
      (w:=exw Q.sites x) (w':=exw Q.sites y) (pres:=π) le_rfl hp
      (K:=K) (fun _ _ _ _ _ => hK _)
    simp only [Pi.zero_apply,zero_mul,sub_zero,hL] at p
    rw [rs_ex x] at p
    exact p

def Bare (P : Params) (Φ : Potential) (C : ℝ) : Prop :=
  ∀ Q π, Fits Q π → Bound (raw P (PhiOn Φ Q .open_) Q π)
    (P.p * Q.vol + C * (P.ε₀ * Q.vol + ((Q.L1:ℝ) + Q.L2)*Q.len))

theorem bare_uniform [FHGR.U.Item3] (τ cμ cp : ℝ) (ht : 0 < τ) (hμ : 0 ≤ cμ) (hp : 0 ≤ cp) :
    ∃ C > 0, ∀ P : Params, POk P τ cμ cp → ∀ Φ : FHG.MPot, FHGR.U.PotOkM P.ε₀ Φ →
    Bare P (fun Y h => Φ Y h []) C := by
  obtain ⟨Cb,_,s⟩ := gen_box ht
  obtain ⟨C,hC,u⟩ := s cμ cp hμ hp
  refine ⟨C+3,by positivity,fun P ok Φ h Q π f => ?_⟩
  obtain ⟨Λ,hΛ,b⟩ := u P ok 0 le_rfl 0 Q (by simp [n3])
  have hK : ∀ x, PhiOn (fun Y h => Φ Y h []) Q .open_ x ≤ P.ε₀ * (3 * Q.vol) := by
    intro x
    rcases lt_or_ge Q.len 1 with l|l
    · rw [small_box (fun w => h.empty w []) l]
      have := ok.e0
      have := Q.hlen
      unfold Box.vol
      positivity
    · exact (le_abs_self _).trans (FH.HX.Ex.phi_bdG h ok.e0 l .open_ [] x)
  refine (bare f hK hΛ).mono (fun _ _ => le_rfl) ?_
  simp [bE,n3] at b
  have u : 0 ≤ ((Q.L1:ℝ) + Q.L2) * Q.len := by have := Q.hlen; positivity
  linarith

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.bare_uniform

