/-
Write the normalized real-field density as the norm of the complex potential. Isolate the precise energy comparison still required.
-/
import FH.CY_GPrice
import FH.HY_S1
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

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ b₀ : V3} {v : Cv8} {u r : ℝ}

variable {N : ℕ} {a : Fin N → V3} {ρ : Fin N → ℝ} {ρ₀ ρ₁ : ℝ}

open FH.RiskH.Prim
variable {Ct ct Λ : ℝ} {rk : FHG.RankRule} {hor : Bool}

local notation "𝓜" => pmC d J P hor
variable {mG : MeasurableSpace (Finset (MkB d J))} {Ki : CbB d J → HB d J → ℕ}
  {ok : Finset (RC d J) → Finset (MkB d J) → Prop}
  {agree : Finset (RC d J) → HB d J → HB d J → Prop}
  {c : Cst} {C₅ R₀ : ℝ}

variable {U : Pot (pmC d J P hor)}

def expr (P : Params) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (ω : HB d J) (G : Finset (MkB d J)) : ℂ :=
  wT P hor J (FH.W.cx f) ω.1 * Complex.exp (U.tot (FH.W.cx f) ω G)

theorem total_eq (h : f.hor = hor) (hs : |f.s| ≤ 1/2)
    (ω : HB d J) (G : Finset (MkB d J)) :
    ‖expr P hor f U ω G‖ₑ = total P f J ω.1 (U.tot (FH.W.cx f) ω G).re := by
  have h0 : 0 ≤ wR P d J f ω.1 := mul_nonneg
    (Finset.prod_nonneg fun _ _ => FH.PD.taR_nn P d f hs _) (Real.exp_pos _).le
  unfold expr total er
  rw [FH.PD.wT_wR P hor d J f h,← ofReal_norm_eq_enorm,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg h0,Complex.norm_exp,ENNReal.ofReal_mul h0]

def Ordinary (P : Params) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc [] w ev ts), cls J (hc [] w ev ts) →
    (U.tot (FH.W.cx f) ⟨_,k⟩ ∅).re = energy Φ (trial d J w .empty ts ev)

def Correction (P : Params) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) (G : Finset (MkB d J)) (Γ : FHG.Graph) :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
    (U.tot (FH.W.cx f) ⟨_,k⟩ G).re ≤ (heads G).card/2 + energy Φ (trial d J w Γ ts ev)

theorem Ordinary.bare (e : Ordinary P hor f U Φ) (h : f.hor = hor) (hs : |f.s| ≤ 1/2) :
    Bare P f Φ d J (fun ω => ‖expr P hor f U ω ∅‖ₑ) := by
  intro w n ev ts ht k b
  dsimp only
  rw [total_eq h hs,e _ _ _ _ ht k b]

theorem Correction.expense (e : Correction P hor f U Φ G Γ) (h : f.hor = hor)
    (hs : |f.s| ≤ 1/2) : Expense P f Φ G Γ (fun ω => ‖expr P hor f U ω G‖ₑ) := by
  intro w n ev ts ht k b
  dsimp only
  rw [total_eq h hs]
  unfold total er
  rw [mul_left_comm _ (ENNReal.ofReal (wR _ _ _ _ _)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (e _ _ _ _ ht k b))) (zero_le _)

#print axioms total_eq
#print axioms Correction.expense
end FH.CY.GT
