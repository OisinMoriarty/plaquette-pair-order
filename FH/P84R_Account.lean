/-
The raw cost below uses eight cubes per marked slab and one loss per
selected cube. The public constant and gain are then independent of
L, J, epsilon and the numbers of marks, edges and flags.
-/
import FH.P84R_Cost
import FH.P84R_Plan
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {Cp B C₂ c δ ρ : ℝ} {L J b ℓ f n r : ℕ}
    {w : World} {R : List FHG.Flag}

def eight (P : Params) (s C₂ : ℝ) :=
  8*(P.p*s^3 + plainExtra s P.σ C₂)

def gross (P : Params) (s C₂ c B : ℝ) (L f n r : ℕ) :=
  n*eight P s C₂ - c*r*s^(3-2*P.γ) + B*f*surface L P.σ

theorem aggregate (bound : |P.p| ≤ Cp) (b₀ : 0 < b) (size : 1 ≤ L)
    (low : (L:ℝ)/4 ≤ side b L) (kp : 0 < P.K)
    (g : 0 ≤ P.γ) (d : P.γ < 1/2) (e : 0 ≤ P.σ) (h : 0 ≤ c)
    (few : n ≤ 3*f) (many : f ≤ (8*P.K)^3*r) :
    gross P (side b L) C₂ c B L f n r ≤
      P.p*(L:ℝ)^2*(n*L:ℕ) + constant b Cp C₂ B*f*surface L P.σ -
        gain P.K c * f * power L P.γ := by
  have cp : 0 ≤ Cp := (abs_nonneg _).trans bound
  have g₁ := gain_le low (by unfold side;positivity) g d h kp many
  have g₂ := mul_le_mul_of_nonneg_left (slab_price bound b₀ size e C₂) (Nat.cast_nonneg (α:=ℝ) n)
  have g₃ := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 3*f by exact_mod_cast few)
    (show 0 ≤ perSlab b Cp C₂ * surface L P.σ by unfold perSlab surface;positivity)
  have g₄ : 0 ≤ (f:ℝ)*surface L P.σ := by unfold surface;positivity
  rw [Nat.cast_mul]
  unfold gross eight constant
  linarith only [g₁,g₂,g₃,g₄]

def World.goal (w : World) (C c0 : ℝ) :=
  w.target w.free (power w.L w.P.γ) (surface w.L w.P.σ) C c0

namespace Schedule
variable {p : Pick P L J ℓ ρ R}

def upper (v : Schedule p δ) (Fu : ℕ → ℝ) (C₂ c B : ℝ) :=
  expW ((v.free.map Fu).sum + gross P ℓ C₂ c B L R.length v.es.length p.indices.card)

end Schedule

theorem terminal_of_schedule (a : State w)
    {p : Pick w.P w.L w.J (FHGR.ellOf b w.L) w.ρ a.R} (v : Schedule p δ)
    (u : 0 < b) (n : 1 ≤ a.f) (bound : |w.P.p| ≤ Cp)
    (g : 0 ≤ w.P.γ) (d : w.P.γ < 1/2) (e : 0 ≤ w.P.σ) (h : 0 ≤ c)
    (raw : a.amount ≤ v.upper w.free C₂ c B) :
    (w.goal (constant b Cp C₂ B) (gain w.P.K c)).terminal a.f a.amount := by
  have one : 1 ≤ w.L := by have := p.grid.Lpos;omega
  have k : 0 < w.P.K := by
    have l : 256 ≤ w.P.K := by exact_mod_cast p.grid.big
    omega
  have step := aggregate (C₂:=C₂) (B:=B) bound u one p.grid.low k g d e h v.few p.many_indices
  refine ⟨v.free,v.duration,v.count n,v.positive,v.total,v.short,raw.trans (expW_le ?_)⟩
  change (v.free.map w.free).sum + gross w.P (side b w.L) C₂ c B w.L a.R.length
    v.es.length p.indices.card ≤ (v.free.map w.free).sum + w.P.p*(w.L:ℝ)^2*(v.es.length*w.L:ℕ)
      + constant b Cp C₂ B*a.R.length*surface w.L w.P.σ -
      gain w.P.K c * a.R.length * power w.L w.P.γ
  linarith only [step]

#print axioms aggregate
#print axioms terminal_of_schedule
end FH.P84R
