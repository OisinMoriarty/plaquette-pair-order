/-
Real-field densities are measurable under the stage regularity hypotheses.
-/
import FH.CY_GWallLaw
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

variable {i : ℕ} {F : Fam (pmC d J P hor) g}

theorem data_meas (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (hU : PotOkC agree c R₀ i U) (hne : ∀ a, (U.sup a).Nonempty)
    (hs : |f.s| ≤ 1/2) (hh : f.hor = hor) :
    DataMeas P hor f U := by
  intro G
  letI : MeasurableSpace (ML 𝓜) := mG
  have ht : Measurable (fun ω : HB d J => U.tot (FH.W.cx f) ω G) :=
    (FH.PF.CN.tot_meas hM hU hne (FH.W.cx f)).comp (measurable_id.prodMk measurable_const)
  have hw : Measurable (fun ω : HB d J => wR P d J f ω.1) :=
    (FH.PD.wR_meas P d J f).comp measurable_subtype_coe
  simp only [total_eq hh hs,total]
  exact hw.ennreal_ofReal.mul (Real.measurable_exp.comp
    (Complex.measurable_re.comp ht)).ennreal_ofReal

theorem leading (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (diag : ∀ G, (∃ X, ok X G) → Diagram G)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f) (hh : f.hor = hor)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J)
    (hU : PotOkC agree c R₀ i U) (hne : ∀ a, (U.sup a).Nonempty)
    (hc : PriceLaw P hor f U Φ ok) :
    FH.HY.Maj 𝓜 ok g (expr P hor f U) (FHG.Zper P g f Φ d J) ρ₀ ρ₁ Ct ct :=
  major hM diag hd hg s hh l0 L k h lo gap (wall_law _ _ _) hc
    (data_meas hM hU hne s.1 hh)

#print axioms data_meas
#print axioms leading
end FH.CY.GT
