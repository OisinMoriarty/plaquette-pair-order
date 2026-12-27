/- An upper probability certificate need not assume a measurable optimizer. -/
import FH.V22_Roster
import FH.V22_Meas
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

def Risk (μ : Mean) (A : FreeList → Prop) (ε : ℝ) :=
  Paid μ (fun fl => if A fl then 0 else 1) ε

namespace Risk
variable {A B : FreeList → Prop} {δ : ℝ}

theorem mono (h : Risk μ A ε) (u : ∀ fl, μ.live fl → A fl → B fl) (t : ε ≤ δ) :
    Risk μ B δ :=
  Paid.mono h (fun fl hl => by split <;> split <;> first | norm_num;done | grind) t

theorem join (h : Risk μ A ε) (g : Risk μ B δ) :
    Risk μ (fun fl => A fl ∧ B fl) (ε+δ) :=
  (Paid.add h g).shrink (fun _ _ => by split_ifs <;> simp_all)

theorem give {f : FreeList → ℝ} (h : Paid μ f C)
    (p : ∀ fl, μ.live fl → 0 ≤ f fl) (t : 0 < y) :
    Risk μ (fun fl => f fl ≤ y) (y⁻¹*C) := by
  refine (h.mul (inv_nonneg.mpr t.le)).shrink ?_
  intro fl hl
  split
  · exact mul_nonneg (by positivity) (p _ hl)
  · rw [← div_eq_inv_mul]
    exact (one_le_div t).mpr (by linarith)

theorem pick (h : Risk μ A ε) {g : FreeList → ℝ≥0∞}
    (hg : ∀ fl, μ.live fl → g fl ≤ 1) (hd : 0 ≤ δ)
    (p : er (δ+ε) < μ.E g) :
    ∃ fl, μ.live fl ∧ A fl ∧ er δ < g fl := by
  by_contra! d
  refine p.not_ge ((Paid.add (Paid.const μ hd) h).le.trans' <| μ.mono ?_)
  intro fl hl
  split
  · simpa using d fl hl ‹A fl›
  · exact (hg fl hl).trans (ENNReal.one_le_ofReal.mpr (by linarith))

end Risk
#print axioms Risk.join
#print axioms Risk.give
#print axioms Risk.pick
end FH.V22
