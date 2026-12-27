/- The probability-one filter keeps all asymptotically reliable bounds at once.
   This avoids any countability restriction on the step alphabets. -/
import FH.V22_Unlikely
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

abbrev Trial := ℕ × FreeList

theorem risk_zero (μ : Mean) (A : FreeList → Prop) (h : ∀ fl, μ.live fl → A fl)
    (d : 0 ≤ ε) : Risk μ A ε := by
  refine (Paid.const μ (show 0 ≤ (0:ℝ) from le_rfl)).mono ?_ d
  intro fl hl
  rw [if_pos (h fl hl)]

def certain (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) : Filter Trial where
  sets := {A | ∀ ε > 0, ∀ᶠ n in atTop, ∀ h : Sample rk (cs n) (ws n),
    Risk h.mean (fun fl => (n,fl) ∈ A) ε}
  univ_sets := fun ε e => Eventually.of_forall fun _ h =>
    risk_zero h.mean _ (fun _ _ => Set.mem_univ _) e.le
  sets_of_superset := fun v t ε e =>
    (v ε e).mono fun _ q h => (q h).mono (fun _ _ a => t a) le_rfl
  inter_sets := by
    intro A B v t ε e
    filter_upwards [v (ε/2) (by positivity),t (ε/2) (by positivity)] with n p q h
    exact ((p h).join (q h)).mono (fun _ _ => id) (by linarith)

theorem certain_top (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) :
    Tendsto Prod.fst (certain rk cs ws) atTop := by
  refine tendsto_def.mpr ?_
  intro A v
  exact fun ε e => (show ∀ᶠ n in atTop, n ∈ A from v).mono fun _ a h =>
    risk_zero h.mean _ (fun _ _ => a) e.le

#print axioms certain_top
end FH.V22
