/-
Pointwise transport of the weighted integrand to the graph convention. The graph field is kept separate and the pin rate is counted once.
-/
import FH.CY_GCurrent
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

theorem products {a m p : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ m) (p0 : 0 ≤ p) (x u v y : ℝ) :
    er ((a*m)*Real.exp x) * (er ((Real.exp u * p)*Real.exp v) * er (Real.exp y)) =
    er m * (er (a*Real.exp (x+(u+v)+y)) * er p) := by
  unfold er
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Real.exp_add]
  ring

def density (P : Params) (J : ℕ) (g : ℝ) (ω : Hs d) :=
  er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω (fun _ _ => True)))

def total (P : Params) (f : FHG.Fld) (J : ℕ) (ω : Hs d) (y : ℝ) :=
  er (wR P d J f ω) * er (Real.exp y)

def bill (P : Params) (g : ℝ) (f : FHG.Fld) (J : ℕ) (ev : Fin n → EvT d)
    (ts : Fin n → ℝ) (s y : ℝ) :=
  er ((∏ i, amplitude P g (ev i).1) * Real.exp (P.τ * P.μ * s +
    ∑ i, f.vec i * current P (tbox d J) (fun i => (ev i).1) s i + y)) *
    FHG.skewF f ⟨n,ts,fun i => (ev i).1⟩

theorem pay (P : Params) (h : 0 ≤ g) (hs : |f.s| ≤ 1/2) (J : ℕ) [NeZero J]
    (G : Finset (MkB d J)) (w : PA.KT d) (ev : Fin n → EvT d) (ts : Fin n → ℝ) (y : ℝ) :
    density P J g (hc (unB G) w ev ts) * total P f J (hc (unB G) w ev ts) y =
      er (g^srcs G) * bill P g f J ev ts (ocR J (hc (unB G) w ev ts) fun _ _ => True) y := by
  unfold density total bill wR
  rw [amplitude_eq,field_eq,skew_eq hs,current_eq]
  refine products ?_ (pow_nonneg h _) (Finset.prod_nonneg fun i _ => skew_nn hs (ev i)) _ _ _ _
  exact Finset.prod_nonneg fun i _ => FH.PD.am_nn P d g h (.inl (ev i))

#print axioms pay
end FH.CY.GT
