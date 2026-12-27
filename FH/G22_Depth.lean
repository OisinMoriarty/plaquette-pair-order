import FH.G22_Tail
import FH.G22_System
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem Series.remote (h : Series rk cs ws es n U Z) {b : Vec → Vec}
    (g : Nice b K) (e : 0 < ε) : ∃ j,
    ∀ᶠ v in (U : Filter Trial), ∀ k ≥ j, reach (cs v.1) k →
      |evalAt cs ws b k v - limit cs ws U b| ≤ ε := by
  have p : 0 < ε/3 := by positivity
  have r := root_top.const_mul (4*rateK K Z)
  rw [mul_zero] at r
  obtain ⟨j,a,y⟩ := ((Metric.tendsto_nhds.mp (h.approach g.cont) _ p).and
    ((r.eventually_le_const p).filter_mono toward)).exists
  refine ⟨j,?_⟩
  filter_upwards [h.cascade,Metric.tendsto_nhds.mp (h.tend g.cont j) _ p] with v u t k d f
  obtain ⟨x,l⟩ := h.cube v.1
  have z := (u.tail x l h.data.pos g f d).trans y
  rw [Real.dist_eq] at t a
  apply abs_le.mpr
  change |evalAt cs ws b j v - evalAt cs ws b k v| ≤ _ at z
  constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2,
    (abs_lt.mp a).1,(abs_lt.mp a).2,(abs_lt.mp t).1,(abs_lt.mp t).2]

#print axioms Series.remote
end FH.G22
