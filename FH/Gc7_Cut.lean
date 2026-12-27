/-
FH.Gc7_Cut. Cut for the Poisson remainder uniform in arbitrarily large log price.
-/
import FH.Gc7_Bands
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}

/-- An explicit event cutoff; K is the current constant, D the pressure constant. -/
def charge (τ : ℝ) := 1 + (massC (Real.exp 1*(Real.exp 1*τ)) 49 + 1056*(Real.exp 1*(Real.exp 1*τ)))
def cut (F : FHG.Fix3) (K D : ℝ) :=
  8*(|charge F.X.P₀.τ| + |D|) + |F.X.Cadm| + |K| + 2

theorem cut_pos (F : FHG.Fix3) (K D : ℝ) : 0 < cut F K D := by unfold cut; positivity

theorem covered (h : 1 ≤ u) (l : 1 ≤ L) (v : Q.vol ≤ 8*u^3) (p : |P.p| ≤ D)
    (eq : P.τ = F.X.P₀.τ)
    (b : J ≤ |F.X.Cadm| * u^3) (n : N ≤ K * u^3) :
    allowance P Q - cut F K D * L * u^3 ≤ -u^3 + (P.p*Q.vol-J-(L-1)*N) := by
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have l0 := zero_le_one.trans l
  have u0 := zero_le_one.trans h
  have q : allowance P Q = charge F.X.P₀.τ * Q.vol := by
    unfold allowance charge limit boosted
    simp only [eq]; ring
  rw [q]
  have vv : charge F.X.P₀.τ * Q.vol - P.p*Q.vol ≤ (|charge F.X.P₀.τ| + |D|)*(8*u^3) := by
    rw [← sub_mul]
    exact mul_le_mul (by linarith only [le_abs_self (charge F.X.P₀.τ),neg_le_abs P.p,p,le_abs_self D]) v v0 (by positivity)
  have nn : (L-1)*N ≤ L*(|K| *u^3) :=
    (mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
      (sub_nonneg.mpr l)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have z : 0 ≤ 8*(|charge F.X.P₀.τ| + |D|) + |F.X.Cadm| + 2 := by positivity
  have ll := mul_le_mul_of_nonneg_right l (mul_nonneg z (show 0 ≤ u^3 by positivity))
  unfold cut
  linarith only [ll,nn,vv,b,show 0 ≤ u^3 by positivity]

#print axioms covered
end FH.Gc7
