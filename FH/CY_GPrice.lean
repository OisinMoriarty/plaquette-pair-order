/-
Transfer C25 to one primitive family. The edge field and the support corrections together use one unit of price per head.
-/
import FH.CY_GPlane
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

omit [NeZero d] [NeZero J] in
theorem spend (h : FHGR.U.GraphOkT d J Γ) (s : SmallField f)
    (j : Γ.E ≤ (heads G).card)
    (l : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1) (ρ : Fin N → ℝ)
    (hr : ∀ i, 0 ≤ ρ i) :
    (heads G).card/2 - FHG.edgeXT Γ f.vec +
      (Λ * Γ.E - 1 * ∑ i, ρ i ^ (3/2:ℝ)) ≤
      Ct * (heads G).card - ct * ∑ i, ρ i ^ (3/2:ℝ) := by
  have w := edge_floor h.toGraphOkT s
  have j' : (Γ.E:ℝ) ≤ (heads G).card := by exact_mod_cast j
  have w' : 0 ≤ ∑ i, ρ i ^ (3/2:ℝ) := Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hr i) _
  linarith [mul_le_mul_of_nonneg_left j' l,mul_le_mul_of_nonneg_right L
    (Nat.cast_nonneg (α:=ℝ) (heads G).card),mul_le_mul_of_nonneg_right k w']

theorem spend_mul {x y z : ℝ} {a b c : ℝ≥0∞} (h : a ≤ er (Real.exp x) * b)
    (u : b ≤ er (Real.exp y) * c) (v : x+y ≤ z) :
    a ≤ c * er (Real.exp z) := by
  refine h.trans ((mul_le_mul_of_nonneg_left u (zero_le _)).trans ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr v)) (zero_le _)

theorem compare (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ ρ₁ Λ 1 d J)
    (hf : Fits G Γ) (hj : FHGR.U.GraphOkT d J Γ) (he : Γ.E ≤ (heads G).card)
    (w : Across rk P g G Γ) (y : Expense P f Φ G Γ A)
    (q : Ready d J ρ₀ ρ₁ a ρ) (m : ∀ i, Separated G (a i) (ρ i)) (ma : Measurable A) :
    (∫⁻ ω, A ω * ∏ i, ∫⁻ t, er ((𝓜).fail g t ω G)
       ∂(𝓜).trLaw (a i) (ρ i) ((𝓜).nT g (ρ i)) ∂muB P J g G) ≤
      FHG.Zper P g f Φ d J *
        er (Real.exp (Ct * (heads G).card - ct * ∑ i, ρ i ^ (3/2:ℝ))) := by
  refine avg_le hM a ρ G (q.law P hor) ma fun v => ?_
  have a' := phase hM w y q m v
  have p := above hf hd hg s.1 (ma.mul (missAll_meas hM a ρ G (q.law P hor) v)) a'
  have u := h Γ _ hj (q.flags v)
  rw [charges] at u
  exact spend_mul p u (spend hj s he l0 L k ρ fun i => by linarith [q.big i])

#print axioms compare
end FH.CY.GT
