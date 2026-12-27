/-
The actual product of flag probabilities in each C12 input only looks
at the interior assumed identical by the conditional coupling.
-/
import FH.Clip_NP_Glass_Flag
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

structure Watch (V : CbB d J) (W : HB d J → ℝ≥0∞) : Prop where
  meas : Measurable W
  bd : ∀ ω, W ω ≤ 1
  reads : ∀ u v, Interior V.1 u v → W u = W v

omit [NeZero J] in
theorem empty_watch (V : CbB d J) : Watch V (fun _ => 1) :=
  ⟨measurable_const,fun _ => le_rfl,fun _ _ _ => rfl⟩

set_option maxHeartbeats 500000 in
theorem watch (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (h : Tests.Input s k hor V e G x ρ) :
    Watch V (miss (s.M d J hor) s.g G x ρ) := by
  have m := (hv.base k d J hor hp).1
  have law : ∀ i v, IsProbabilityMeasure ((s.M d J hor).law v (x i) (ρ i)) := h.law hc hp
  have ma := miss_m (M:=s.M d J hor) (x:=x) (r:=ρ) m G law
  have bd := miss_le (M:=s.M d J hor) (x:=x) (r:=ρ) s.g G law
  refine ⟨ma,bd,?_⟩
  intro u v t
  apply miss_loc (x:=x) (r:=ρ) m G
  intro i
  have b (Q : CbB d J) (a : Tb (x i) (ρ i) Q.1) :
      agB (cls' Q.1) u v := by
    refine t.read fun z hz => ?_
    have sub : cls' Q.1 ⊆ Bl (d:=d) (J:=J) (x i) (2 * ρ i) :=
      (trialC a (h.radius hc i)).1
    have hy : z ∈ Bl (d:=d) (J:=J) (x i) (16 * ρ i) :=
      m.bgeo.mono _ _ _ (by linarith [h.radius hc i]) (sub hz)
    exact lt_of_lt_of_le (by linarith [V.2.2.1]) (h.bound i z hy).2
  exact pass (s.M d J hor) (x i) (ρ i) _ (fun Q => agB (cls' Q.1) u v) (h.law hc hp i)
    fun k => (lawC k (x i) (h.radius hc i) (h.period hc hp i)).2.mono b

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.watch
