/-
Local constants for aligned cubes. The same error expression covers the unaligned unit cubes used by the adaptive decomposition.
-/
import FH.DT_ProbeTimes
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


namespace Inspect
open Classical FH.F4 FH.BR Transfer Temporal Mirror
variable {m : ℕ} {Q B : Box} {P : Params} {Φ : FHG.MPot} {z : State}
variable {τ cμ cp C d e ε α t s x y : ℝ} {j : ℤ} {π : List Timed} {A B₁ : Finset ℝ}
variable {u : ℕ → ℝ} {K : Finset ℕ} {i j' : ℕ}
open Partition
variable {str q : ℝ}


def rateC (τ C e : ℝ) := e + (489 + net τ * (wide τ C + 1027))

def charge (P : Params) (τ C e : ℝ) (Q : Box) (K : Finset ℕ) :=
  P.p*Q.vol + rateC τ C e * Q.s^(2+P.σ) - net τ*(Q.s^2*K.card)

theorem domain_dur (r : PieceDomain m Q) : Q.len = Q.s := by
  rcases r with h|⟨_,_,h,_⟩
  · exact h.2.2.trans h.2.1.symm
  exact h.1.2.2.2

theorem domain_plate (r : PieceDomain m Q) (h : wide τ C ≤ Q.s) : Plate m Q.s Q := by
  have k := (max_le_iff.1 h).1
  rcases r with v|⟨n,a,g,w⟩
  · linarith [v.2.1]
  obtain ⟨⟨lat,eq,_,len⟩,side,l,i,j,t,x,y,start⟩ := g
  have lo : mark Q.t0 := ⟨t,start⟩
  have mt : mark Q.s := ⟨n,by push_cast; exact side⟩
  exact ⟨⟨lat,eq,l.trans side.symm,rfl,by linarith,w,⟨n,a,side⟩,i,j,x,y⟩,lo,
    by rw [Box.t1,len]; exact lo.add mt,len.le⟩

theorem net_pos (g : 0 < gross τ) : 0 < net τ := by unfold net; positivity

theorem rate_bound (g : 0 < gross τ) (r : PieceDomain m Q) (hσ : 0 < P.σ) :
    (489 + net τ * (wide τ C + 1027)) * Q.s^2 ≤
      (rateC τ C e-e) * Q.s^(2+P.σ) := by
  have h := (domain_len r).trans_eq (domain_dur r)
  have a : 0 ≤ wide τ C := le_trans (by norm_num) (le_max_left _ _)
  have z := net_pos g
  rw [rateC,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (FH.R8.rpow_side h hσ) (by positivity)

theorem full_cost (g : 0 < gross τ) (r : PieceDomain m Q) (hσ : 0 < P.σ)
    (hε : P.ε₀ ≤ 1) (h : (K.card:ℝ) ≤ t+1026) :
    bill P (price P e Q.s) Q + (cap Q.s P.ε₀ - net τ*Q.s^2*t) ≤
      charge P τ C e Q K := by
  have a : 0 ≤ wide τ C := le_trans (by norm_num) (le_max_left _ _)
  have z := net_pos g
  have hs := (domain_len r).trans_eq (domain_dur r)
  have u : 0 < Q.s := by linarith
  have m := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ net τ*Q.s^2)
  unfold bill charge cap
  rw [domain_dur r,price_eq _ _ u]
  have t₁ := rate_bound (C:=C) (e:=e) g r hσ
  linarith only [t₁,m,mul_le_mul_of_nonneg_left hε (sq_nonneg Q.s),
    show 1 ≤ Q.s^2 by nlinarith,
    show 0 ≤ net τ * (wide τ C+1) * Q.s^2 by positivity]

theorem tiny_cost (g : 0 < gross τ) (r : PieceDomain m Q) (hσ : 0 < P.σ)
    (h : (K.card:ℝ) ≤ wide τ C + 1) :
    P.p*Q.vol + e*Q.s^(2+P.σ) ≤ charge P τ C e Q K := by
  have z := net_pos g
  have m := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ net τ*Q.s^2)
  unfold charge
  linarith only [rate_bound (C:=C) (e:=e) g r hσ,m,sq_nonneg Q.s,
    show 0 ≤ net τ*Q.s^2 by positivity]

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.full_cost

