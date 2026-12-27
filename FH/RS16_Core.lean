/-
G.16 through the full core integral with the reference potential at its original scale. No assumption on the number of interior events.
-/
import FH.RS16_Embed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} {H H' : History}

def total (P : Params) (D Cq Ce h : ℝ) (d : ℕ) (Q : Box) :=
  Q.sites.card * Real.log 16 + fullCharge P D Cq Ce h d

theorem core (hc : Q.IsCube) (hl : (Q.L1:ℝ) = Q.s) (ht : ∃ j : ℤ, Q.t0 = j + 1/2)
    (hd : d = Q.L1 + 2*1*b₀)
    (hμ : |μ| ≤ 1) (hν : |(prm M A q μ ρ).ν| ≤ 6) (hb : FHG.n3 β ≤ 1)
    (h₀ : 0 ≤ z₀) (hz : z₀ ≤ Real.exp (-h)) (ha : 0 ≤ h)
    (hZ : FHGR.U.PotOkM q.ε₀ (Pref M A q μ D)) (hD : 0 < D) (hq : 0 < Cq) :
    FHGR.coreInt M A q μ ρ D z₀ β Q (FHGR.EvE Q D Cq Ce) ≤
      er (Real.exp (total (prm M A q μ ρ) D Cq Ce h d Q)) *
        FHG.Zper (prm M A q μ ρ) (Real.exp (-h)) (FHG.Fld.of β) (Pref M A q μ D) d d := by
  let P := prm M A q μ ρ
  have p : PotOk P (unmarked M A q μ D) := bare_ok hZ.toPotOkM
  obtain ⟨o,r,U,e1,e2,t,f⟩ := recenter hc hl ht hd
  rw [total,← er_exp,mul_assoc]
  refine words (fun w v => (moving_fixed p e1 e2 t).trans ?_)
  exact embed hμ hν hb h₀ hz ha hZ hD hq f _ _

#print axioms core
end FH.RS16
