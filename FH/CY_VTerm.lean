/-
The two finite-label integrals need pointwise estimates only on regular histories.
-/
import FH.CY_VBase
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

def Cost (P : Params) (g : ℝ) (f : FHG.Fld) (Φ : FHG.MPot) (G : Finset (MkB d J))
    (Γ : FHG.Graph) (A : HB d J → ℝ≥0∞) : Prop :=
  ∀ w n (ev : Fin n → EvT d) ts, Regular g G ev ts →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
    A ⟨_,k⟩ ≤ er (Real.exp ((heads G).card/2:ℝ)) *
      total P f J (hc (unB G) w ev ts) (energy Φ (trial d J w Γ ts ev))

def FreeCost (P : Params) (g : ℝ) (f : FHG.Fld) (Φ : FHG.MPot)
    (d J : ℕ) [NeZero d] (A : HB d J → ℝ≥0∞) : Prop :=
  ∀ w n (ev : Fin n → EvT d) ts, Regular g (∅ : Finset (MkB d J)) ev ts →
  ∀ k : Can J (hc [] w ev ts), cls J (hc [] w ev ts) →
    A ⟨_,k⟩ = total P f J (hc [] w ev ts) (energy Φ (trial d J w .empty ts ev))

theorem free_regular (hd : 2 ≤ d) (hg : 0 ≤ g) (hs : |f.s| ≤ 1/2)
    (m : Measurable A) (a : FreeCost P g f Φ d J A) :
    ∫⁻ ω, A ω ∂muB P J g ∅ = FHG.Zper P g f Φ d J := by
  rw [pmIntegral P g ∅ m,FHG.Zper,torIntegral,
    show FHG.edgeXT .empty f.vec = 0 by simp [FHG.edgeXT,FHG.Graph.empty],
    Real.exp_zero,show er 1 = 1 from ENNReal.ofReal_one,one_mul]
  unfold collect
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n =>
    Finset.sum_congr rfl fun ev _ => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (simp_meas n (J:ℝ)),
    fresh_clock (∅ : Finset (MkB d J)) n] with ts ht hh
  have k := free_canonical w ev ht
  rw [formula fits_empty hd k P hg hs]
  dsimp only [pmTerm]
  have hp := paid_pins (P:=P) (g:=g) (ts:=ts) (ev:=ev) (w:=w) (G:=(∅ : Finset (MkB d J)))
  simp only [unB,Finset.toList_empty,List.filterMap_nil] at k hp ⊢
  split_ifs with h u u
  · by_cases hn : density P J g (hc [] w ev ts) = 0
    · rw [hn,zero_mul,zero_mul]
    rw [mul_one,a w n ev ts ⟨ht,hh,hp hn⟩ h.1 h.2]
  · exact (u h.2).elim
  · exact (h ⟨k,u⟩).elim
  · rfl

#print axioms free_regular
end FH.CY.GT
