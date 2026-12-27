/-
Sufficient pathwise real-part comparisons and the marked probability inequality.
-/
import FH.CY_VBound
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

def NoEdges (P : Params) (hor : Bool) (g : ℝ) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) :=
  ∀ w n (ev : Fin n → EvT d) ts, Regular g (∅ : Finset (MkB d J)) ev ts →
  ∀ k : Can J (hc [] w ev ts), cls J (hc [] w ev ts) →
    (U.tot (FH.W.cx f) ⟨_,k⟩ ∅).re = energy Φ (trial d J w .empty ts ev)

def WithEdges (P : Params) (hor : Bool) (g : ℝ) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) (G : Finset (MkB d J)) (Γ : FHG.Graph) :=
  ∀ w n (ev : Fin n → EvT d) ts, Regular g G ev ts →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
    (U.tot (FH.W.cx f) ⟨_,k⟩ G).re ≤ (heads G).card/2 + energy Φ (trial d J w Γ ts ev)

theorem NoEdges.bare (e : NoEdges P hor g f U Φ) (h : f.hor = hor) (hs : |f.s| ≤ 1/2) :
    FreeCost P g f Φ d J (fun ω => ‖expr P hor f U ω ∅‖ₑ) := by
  intro w n ev ts ht k b
  dsimp only
  rw [total_eq h hs,e _ _ _ _ ht k b]

theorem WithEdges.expense (e : WithEdges P hor g f U Φ G Γ) (h : f.hor = hor)
    (hs : |f.s| ≤ 1/2) : Cost P g f Φ G Γ (fun ω => ‖expr P hor f U ω G‖ₑ) := by
  intro w n ev ts ht k b
  dsimp only
  rw [total_eq h hs]
  unfold total er
  rw [mul_left_comm _ (ENNReal.ofReal (wR _ _ _ _ _)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (e _ _ _ _ ht k b))) (zero_le _)

def Price (P : Params) (g : ℝ) (hor : Bool) (f : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) (Ω : Finset (RC d J) → Finset (MkB d J) → Prop) : Prop :=
  ∀ (G : Finset (MkB d J)) l, (∃ X, Ω X G) → Diagram G → Fine G l → WithEdges P hor g f U Φ G (tour l)

theorem general (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (diag : ∀ G, (∃ X, ok X G) → Diagram G)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f) (hh : f.hor = hor)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J)
    (hc : Price P g hor f U Φ ok)
    (hm : DataMeas P hor f U) :
    FH.HY.Maj 𝓜 ok g (expr P hor f U) (FHG.Zper P g f Φ d J) ρ₀ ρ₁ Ct ct := by
  intro G hG N a ρ hy hj _ hs
  obtain ⟨l,p⟩ := (diag _ hG).fine
  have q : Ready d J ρ₀ ρ₁ a ρ := ⟨hy,
    fun i => lo.trans (hy i).1,fun i => le_trans
      (mul_le_mul_of_nonneg_left (hy i).2 (by norm_num)) gap,hj⟩
  exact regular_compare hM hd hg s l0 L k h (tour_fits p) (tour_ok (diag _ hG) p) p.count
    (wall_law rk P g _ _ (diag _ hG) p) ((hc _ _ hG (diag _ hG) p).expense hh s.1) q hs (hm G)

#print axioms general
end FH.CY.GT
