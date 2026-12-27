/-
F.14 for checkerboards, without flags or pins, keeping the exact smallness term rather than imposing another scale threshold.
-/
import FH.DT_PositiveBare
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

def discount (τ cμ cp ε : ℝ) : ℝ := τ/8 - (cp + 2*τ*cμ)*ε

theorem checker_loss {τ cμ cp : ℝ} (ok : POk P τ cμ cp)
    {Φ : Potential} (h : ∀ w, Φ ∅ w = 0) (ht : Q.len ≤ span τ)
    (hs : E ⊆ Q.sites)
    (hp : ∀ q ∈ π, Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 ∧ ∀ u ∈ q.us, u.x ∈ E) :
    Bound (select (choices Q.sites) (raw P (PhiOn Φ Q .open_) Q π))
      (P.p*Q.vol - discount τ cμ cp P.ε₀ * Q.vol + speed τ * E.card * Q.len + 4) := by
  rw [← ok.tau] at ht ⊢
  refine (open_checker P h ht hs hp).mono (fun _ _ => le_rfl) ?_
  have t := P.hτ
  have v : 0 ≤ Q.vol := by have := Q.hlen; unfold Box.vol; positivity
  have u := pressure ok.tie
  have a : 2*P.τ*|P.μ| ≤ P.p - discount P.τ cμ cp P.ε₀ := by
    unfold discount
    linarith [mul_le_mul_of_nonneg_left ok.mu t.le]
  have w := mul_le_mul_of_nonneg_right a v
  have z : (Q.sites.card:ℝ) * Q.len = Q.vol := by simp [Box.sites, Box.vol]
  unfold fee diag
  calc
    _ = 2*P.τ*|P.μ| * Q.vol + speed P.τ*E.card*Q.len + 4 := by rw [← z]; ring
    _ ≤ _ := by linarith

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.checker_loss

