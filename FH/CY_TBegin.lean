/-
Instantiate the local C.12(b) induction for the concrete rate-zero model.
-/
import FH.CY_TSide
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

omit [NeZero J] in
theorem credit_prod (Q : Box) (v : Fin 3 → ℝ) (G : Finset (MkB d J)) :
    credit Q v G = ∏ z ∈ G, Complex.exp (gain Q v z : ℂ) := by
  rw [credit,Complex.ofReal_sum,Complex.exp_sum]

def dr (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) (v : Fin 3 → ℝ) :
    Drift (pmC d J P hor) (tilt v) where
  lift Q z := Complex.exp (gain Q.1 v z : ℂ)
  eq Q h A := by
    refine ⟨phase P Q.1 v (extC Q.1 h.1 A),Complex.exp_ne_zero _,?_⟩
    intro G p
    filter_upwards [displacement P hor Q h A v p] with ω t
    have k := t.2
    rw [credit_prod] at k
    exact ⟨fun z hz a => a (t.1 z hz),k⟩

theorem drBase (hD : D₀.Good) (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool)
    (κ : ℝ) (v : Fin 3 → ℝ) :
    DrStage (dr d J P hor v) (Pot.zero _) (famC (F0B b ε P hor d J κ 0)) := by
  refine ⟨?_,fun Z => Eventually.of_forall ?_⟩
  · intro a
    exact Empty.elim a
  intro θ V p a ω G s
  have y : NoSrc (((F0B b ε P hor d J κ 0).lab Z).marks θ) :=
    fun z hz => not_not.mp (a z hz)
  have k := primitive (V:=V) hD b ε P hor κ Z θ p y v ω G s
  rw [credit_prod] at k
  exact k

#print axioms drBase
end FH.CY
