import FH.T22_Input
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {c : Case} {w : Wit} {f : Flag}
    {h : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k d : ℕ}
    {q : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {X : FHG.Fix3} {Cs ps B L M N τ r ξ Z : ℝ} {l : FluxSys} {U : Ultrafilter Trial}

theorem speed_u (hy : FixOk Y) (t : FH.U.Sq rk Y cs) :
    Tendsto (fun n => (cs n).T) atTop atTop := by
  apply tendsto_atTop_mono' _ _ t.top
  filter_upwards [FH.U.ev_rates hy t 1 one_pos] with n v
  have g : 0 < (cs n).P.σ := by rw [(t.pri n).same.2.2.1]; exact hy.g11.1
  simpa only [one_mul] using (Real.self_le_rpow_of_one_le (show 1 ≤ (cs n).D from by
      linarith [v.1]) (show 1 ≤ 2 + (cs n).P.σ by linarith)).trans v.2.2.2.1

theorem obeys_u (hy : FixOk Y) (t : FH.U.Sq rk Y cs) (u : StepTests rk Y cs ws q)
    (l : Floors rk Y cs ws B) : Obeys rk Y cs ws q B := by
  intro Z
  filter_upwards [u Z] with j m ε e δ d
  obtain ⟨I,hI,hh⟩ := roster Z j
  have r : ∀ᶠ n in atTop, ∀ a ∈ I, V22.Pressure rk Y (cs n) (ws n) q j a (ε/4) :=
    (eventually_all_finset I).mpr fun a ha => m a (hI a ha) _ (by positivity)
  have p := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((speed_u hy t).const_mul_atTop (by positivity : 0 < ε/2))).const_mul (I.card:ℝ)
  simp only [Function.comp_def,mul_zero,←neg_mul] at p
  filter_upwards [l (ε/4) (by positivity),r,p.eventually_le_const d] with n a b z h
  exact (obey h a hh b).mono (fun _ _ => id) z

#print axioms speed_u
#print axioms obeys_u
end FH.T22
