/-
The zero-field comparison and real-field tail bound with regular histories only.
-/
import FH.CY_VPrice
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

theorem zero_bridge (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (diag : ∀ G, (∃ X, ok X G) → Diagram G)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g (zeroAxis hor) Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J)
    (hU : PotOkC agree c R₀ i U) (hne : ∀ a, (U.sup a).Nonempty)
    (hc : Price P g hor (zeroAxis hor) U Φ ok)
    (ho : NoEdges P hor g (zeroAxis hor) U Φ) :
    FH.HY.TopR 𝓜 ok g U ρ₀ ρ₁ Ct ct := by
  have s := zero_small hor
  have a := general hM diag hd hg s rfl l0 L k h lo gap hc (data_meas hM hU hne s.1 rfl)
  have e := free_regular hd hg s.1 (data_meas hM hU hne s.1 rfl ∅) (ho.bare rfl s.1)
  rw [← e,eq_expr,zero_cx] at a
  exact a

theorem field_error (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (diag : ∀ G, (∃ X, ok X G) → Diagram G)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f) (hh : f.hor = hor)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ c.r₀ (c.Rj R₀ (i-1)) Λ 1 d J)
    (lo : 3000 ≤ c.r₀) (gap : 200*c.Rj R₀ (i-1) ≤ min (d:ℝ) J)
    (hc : Price P g hor f U Φ ok) (hk : OkC (M:=𝓜) ok) (hC : c.Ok)
    (h₁ : 1 ≤ R₀) (h₂ : 2 * c.C4 ≤ R₀) (pr : FH.R6.CN.Pre5 mG ok agree c R₀ i U F)
    (hne : ∀ a, (U.sup a).Nonempty) (md : FH.PF.Md5 𝓜 mG g agree c.ys)
    (hy : ‖FH.W.cx f‖ ≤ c.del R₀ i) (hCt : Ct ≤ c.κ) (hct : c.c₀ ≤ ct) :
    let Z := FHG.Zper P g f Φ d J
    Z + ‖Zrep U F (FH.W.cx f) - FH.C.Zper 𝓜 g U (FH.W.cx f)‖ₑ ≤
      Z * er (Real.exp (Fintype.card (RC d J) * Real.exp (-(c.lam R₀ i * 2 ^ i)))) := by
  have a := general hM diag hd hg s hh l0 L k h lo gap hc (data_meas hM pr.pot hne s.1 hh)
  rw [eq_expr] at a
  exact FH.HY.sum_le hM hk hC h₁ h₂ pr hne md hy hCt hct a

#print axioms zero_bridge
#print axioms field_error
end FH.CY.GT
