import FH.G22_Ideal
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

variable {b : Vec → Vec} {r : Vec → ℝ}

theorem small_ball (g : Continuous b) (e : Continuous r) (p : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ zone, ∀ y ∈ zone, dist x y < δ →
      (∀ o, |b x o - b y o| ≤ ε) ∧ r y ≤ r x + ε := by
  obtain ⟨d,u,a⟩ := Metric.uniformContinuousOn_iff.mp
    (zone_compact.uniformContinuousOn_of_continuous g.continuousOn) ε p
  obtain ⟨t,v,h⟩ := Metric.uniformContinuousOn_iff.mp
    (zone_compact.uniformContinuousOn_of_continuous e.continuousOn) ε p
  refine ⟨_,lt_min u v,fun x hx y hy z => ⟨?_,?_⟩⟩
  · have w := a x hx y hy (lt_min_iff.mp z).1
    rw [dist_eq_norm] at w
    intro o
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (b x - b y) o).trans w.le)
  · have w := h x hx y hy (lt_min_iff.mp z).2
    rw [Real.dist_eq] at w
    linarith [(abs_lt.mp w).1]

theorem net (p : 0 < δ) :
    ∃ T : Finset Vec, ∀ x ∈ zone, ∃ y ∈ T, y ∈ zone ∧ dist x y < δ := by
  obtain ⟨t,ht,u,v⟩ := zone_compact.finite_cover_balls p
  refine ⟨u.toFinset,fun x hx => ?_⟩
  obtain ⟨y,hy,w⟩ := Set.mem_iUnion₂.mp (v hx)
  exact ⟨y,u.mem_toFinset.mpr hy,ht hy,w⟩

#print axioms small_ball
#print axioms net
end FH.G22
