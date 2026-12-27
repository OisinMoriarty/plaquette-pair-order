/-
The real-field marked comparison on the path model from the ordinary graph bound, with explicit hypotheses for the wall and energy transports.
-/
import FH.CY_GTotal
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

def WallLaw (rk : FHG.RankRule) (P : Params) (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] : Prop :=
  ∀ (G : Finset (MkB d J)) l, Diagram G → Fine G l → Across rk P g G (tour l)

def PriceLaw (P : Params) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) (Ω : Finset (RC d J) → Finset (MkB d J) → Prop) : Prop :=
  ∀ (G : Finset (MkB d J)) l, (∃ X, Ω X G) → Diagram G → Fine G l → Correction P hor f U Φ G (tour l)

def DataMeas (P : Params) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor)) :=
  ∀ G, Measurable (fun ω => ‖expr P hor f U ω G‖ₑ)

theorem ordinary (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f)
    (h : f.hor = hor) (hm : DataMeas P hor f U) (ho : Ordinary P hor f U Φ) :
    (∫⁻ ω, ‖expr P hor f U ω ∅‖ₑ ∂muB P J g ∅) = FHG.Zper P g f Φ d J :=
  bare hd hg s.1 (hm _) (ho.bare h s.1)

theorem major (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (diag : ∀ G, (∃ X, ok X G) → Diagram G)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f) (hh : f.hor = hor)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J)
    (hw : WallLaw rk P g d J) (hc : PriceLaw P hor f U Φ ok)
    (hm : DataMeas P hor f U) :
    FH.HY.Maj 𝓜 ok g (expr P hor f U) (FHG.Zper P g f Φ d J) ρ₀ ρ₁ Ct ct := by
  intro G hG N a ρ hy hj _ hs
  obtain ⟨l,p⟩ := (diag _ hG).fine
  have q : Ready d J ρ₀ ρ₁ a ρ := ⟨hy,
    fun i => lo.trans (hy i).1,fun i => le_trans
      (mul_le_mul_of_nonneg_left (hy i).2 (by norm_num)) gap,hj⟩
  exact compare hM hd hg s l0 L k h (tour_fits p) (tour_ok (diag _ hG) p) p.count
    (hw _ _ (diag _ hG) p) ((hc _ _ hG (diag _ hG) p).expense hh s.1) q hs (hm G)

#print axioms major
end FH.CY.GT
