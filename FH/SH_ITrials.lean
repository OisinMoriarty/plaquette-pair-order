/-
  Each trial has the same admission event at both high finite prices, for arbitrary phases and arbitrary trial modes.
-/
import FH.SH_IHigh
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem High.padm (h : High P s H) (h' : High P s H') (hr : 0 < F.r) (hs : 2*F.r ≤ s)
    (rk : RankRule) (m : MHist) : F.padm rk P H m = F.padm rk P H' m := by
  classical
  let f (a : ℝ≥0∞) (T : Box) : ℝ≥0∞ := if Admitted P a T (candRec rk m T) then 1 else 0
  have he (ph : Phase) (u : ℝ) (hu : u ∈ Set.Icc F.r (2*F.r)) :
      placeE (1/8) u (fun v => f H (cand ph F.x u v)) =
      placeE (1/8) u (fun v => f H' (cand ph F.x u v)) := by
    refine congrArg (placeE (1/8) u) (funext fun v => ?_)
    simp only [f,h.same h' _ (T:=cand ph F.x u v) (hr.trans_le hu.1) (hu.2.trans hs)]
  change F.avg (f H) = F.avg (f H')
  unfold Flag.avg
  refine tsum_congr fun ph => ?_
  split_ifs
  · exact congrArg (_ * ·) (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Icc (he ph)))
  · rw [he ph _ ⟨le_rfl,by linarith⟩]

theorem High.prob (h : High P s H) (h' : High P s H') (hr : 0 < F.r) (hs : 2*F.r ≤ s)
    (rk : RankRule) (m : MHist) : F.prob rk P H m = F.prob rk P H' m := by
  have hu : F.r ≤ s := by linarith
  unfold Flag.prob
  rw [h.padm h' hr hs,h.scale _ hr hu,h'.scale _ hr hu]

theorem High.votes (h : High c.P c.D c.H) (h' : High c.P c.D H')
    (hk : 2 ≤ c.P.K) (hr : 0 < c.r₀)
    (hf : FlagsOk c.P c.r₀ c.D w.Q w.Fl) (rk : RankRule) (fl : FreeList) :
    Gauge.votes rk c w c.H fl = Gauge.votes rk c w H' fl := by
  refine congrArg List.prod (List.map_congr_left fun F hF => ?_)
  obtain ⟨h₁,h₂⟩ := hf.scale F hF
  have hk' : 2 ≤ (c.P.K:ℝ) := by exact_mod_cast hk
  have hl := hr.trans_le h₁
  have hu := (le_div_iff₀ (by linarith : 0 < (c.P.K:ℝ))).mp h₂
  exact h.prob h' hl (by nlinarith) rk _

#print axioms High.votes
end FH.QG.SH.Gauge
