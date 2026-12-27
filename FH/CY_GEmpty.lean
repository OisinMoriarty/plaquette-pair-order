/-
For the empty marker list the same transport is an identity. No marker or surface error occurs.
-/
import FH.CY_GCompare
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

def Bare (P : Params) (f : FHG.Fld) (Φ : FHG.MPot) (d J : ℕ) [NeZero d]
    (A : HB d J → ℝ≥0∞) :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc [] w ev ts), cls J (hc [] w ev ts) →
  A ⟨_,k⟩ = total P f J (hc [] w ev ts) (energy Φ (trial d J w .empty ts ev))

theorem bare (hd : 2 ≤ d) (hg : 0 ≤ g) (hs : |f.s| ≤ 1/2)
    (m : Measurable A) (a : Bare P f Φ d J A) :
    ∫⁻ ω, A ω ∂muB P J g ∅ = FHG.Zper P g f Φ d J := by
  rw [pmIntegral P g ∅ m,FHG.Zper,torIntegral,
    show FHG.edgeXT .empty f.vec = 0 by simp [FHG.edgeXT,FHG.Graph.empty],
    Real.exp_zero,show er 1 = 1 from ENNReal.ofReal_one,one_mul]
  unfold collect
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n =>
    Finset.sum_congr rfl fun ev _ => setLIntegral_congr_fun (simp_meas n J) fun ts ht => ?_
  have k := free_canonical w ev ht
  rw [formula fits_empty hd k P hg hs]
  dsimp only [pmTerm]
  simp only [unB,Finset.toList_empty,List.filterMap_nil] at k ⊢
  split_ifs with h u u
  · rw [mul_one,a w n ev ts ht h.1 h.2]
  · exact (u h.2).elim
  · exact (h ⟨k,u⟩).elim
  · rfl

#print axioms bare
end FH.CY.GT
