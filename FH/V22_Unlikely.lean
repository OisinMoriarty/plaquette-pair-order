/- Uniform pressure-test success at each sufficiently fine, fixed resolution. -/
import FH.V22_Obey
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}

theorem speed (hy : FixOk Y) (t : Sq rk Y cs) :
    Tendsto (fun n => (cs n).T) atTop atTop := by
  apply tendsto_atTop_mono' _ _ t.top
  filter_upwards [ev_rates hy t 1 one_pos] with n v
  have g : 0 < (cs n).P.σ := by rw [(t.pri n).same.2.2.1]; exact hy.g11.1
  simpa only [one_mul] using (Real.self_le_rpow_of_one_le (show 1 ≤ (cs n).D from by
      linarith [v.1]) (show 1 ≤ 2 + (cs n).P.σ by linarith)).trans v.2.2.2.1

def Obeys (rk : RankRule) (Y : Fixd) (cs : ℕ → Case) (ws : ℕ → Wit)
    (q : Vec → ℝ) (B : ℝ) :=
  ∀ Z : Finset Vec, ∀ᶠ j in atTop, ∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop,
    ∀ h : Sample rk (cs n) (ws n), Risk h.mean (Answers Y (cs n) (ws n) q Z j (B+ε)) δ

theorem obeys (hy : FixOk Y) (t : Sq rk Y cs) (u : StepTests rk Y cs ws q)
    (l : Floors rk Y cs ws B) : Obeys rk Y cs ws q B := by
  intro Z
  filter_upwards [u Z] with j m ε e δ d
  obtain ⟨I,hI,hh⟩ := roster Z j
  have r : ∀ᶠ n in atTop, ∀ a ∈ I, Pressure rk Y (cs n) (ws n) q j a (ε/4) :=
    (eventually_all_finset I).mpr fun a ha => m a (hI a ha) _ (by positivity)
  have p := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((speed hy t).const_mul_atTop (by positivity : 0 < ε/2))).const_mul (I.card:ℝ)
  simp only [Function.comp_def,mul_zero,←neg_mul] at p
  filter_upwards [l (ε/4) (by positivity),r,p.eventually_le_const d] with n a b z h
  exact (obey h a hh b).mono (fun _ _ => id) z

#print axioms speed
#print axioms obeys
end FH.V22
