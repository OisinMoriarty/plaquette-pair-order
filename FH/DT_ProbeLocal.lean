/-
An unpinned checkerboard test on an arbitrary subset of a separated time mesh, in each member of an aligned cube decomposition.
-/
import FH.DT_ProbeCubes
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


def Local (P : Params) (Φ : FHG.MPot) (m : ℕ) (τ C e : ℝ) : Prop :=
  ∀ {Q π u K}, PieceDomain m Q → Wall Q π → Spaced u →
    (∀ i ∈ K, Q.t0 ≤ u i ∧ u i ≤ Q.t1) → (∀ i ∈ K, clean τ π (u i)) →
    ∀ w v : XR Q.sites, observed P Φ Q π (tests Q u K) w v ≤ er (Real.exp (charge P τ C e Q K))

theorem local_estimate (ok : POk z.P τ cμ cp) (hs : FH.KQ.Sup z Φ)
    (ch : Chron z.Φ) (b : Bare z.P z.Φ C) (hC : 0 ≤ C)
    (h : 0 ≤ str) (he : 0 ≤ e) (hc : Cubic z m str q e) (hσ : 0 < z.P.σ)
    (hε : z.P.ε₀ ≤ tiny τ cμ cp C) :
    Local z.P Φ m τ C e := by
  intro Q π u K r p g rng k w v
  have hp : 0 < gross τ := ok.tau ▸ gross_pos z.P
  by_cases hd : wide τ C ≤ Q.s
  · have f := ready ok hs ch b hC h he hc hd hε
    let T := K.filter fun i => Room Q (u i)
    have z' := f.series (domain_plate r hd) p g (K:=T)
      (fun i hi => k i (Finset.mem_filter.1 hi).1) (fun i hi => (Finset.mem_filter.1 hi).2)
    exact (Bound.entry z' w v).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (full_cost hp r hσ hs.2.small (room_loss g rng))))
  have z' : (K.card:ℝ) ≤ wide τ C + 1 := by
    have l := card_window g (by unfold Box.t1; linarith [Q.hlen] : Q.t0 ≤ Q.t1) rng
    rw [Box.t1,domain_dur r] at l
    linarith
  exact (subobserved (Finset.empty_subset _) w v).trans
    ((volume_prescribed hs hc h r p w v).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (tiny_cost hp r hσ z'))))

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.local_estimate

