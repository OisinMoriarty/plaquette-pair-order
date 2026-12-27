/-
Integrated comparison for every marked family and rate. The hypotheses are used only on canonical, closed slices at simple free clocks.
-/
import FH.CY_GFormula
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

def Above (P : Params) (f : FHG.Fld) (Φ : FHG.MPot) (d J : ℕ) [NeZero d] (G : Finset (MkB d J))
    (Γ : FHG.Graph) (A : HB d J → ℝ≥0∞) (B : FHG.THist → ℝ≥0∞) (D : ℝ) :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
  let H := trial d J w Γ ts ev
  A ⟨_,k⟩ ≤ er (Real.exp D) * (total P f J (hc (unB G) w ev ts) (energy Φ H) * B H)

theorem above (hp : Fits G Γ) (hd : 2 ≤ d) (hg : 0 ≤ g) (hs : |f.s| ≤ 1/2)
    (m : Measurable A) {D : ℝ} (a : Above P f Φ d J G Γ A B D) :
    ∫⁻ ω, A ω ∂muB P J g G ≤
      er (Real.exp (D - FHG.edgeXT Γ f.vec)) * FHG.ZT P g f Φ d J Γ B := by
  rw [pmIntegral P g G m,torIntegral,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,sub_add_cancel,collect_mul]
  refine collect_mono fun w n ev ts ht => ?_
  dsimp only [pmTerm]
  split_ifs with u
  · rw [formula hp hd u.1 P hg hs,if_pos u.2]
    exact (mul_le_mul_of_nonneg_left (a w n ev ts ht u.1 u.2) (bot_le : 0 ≤ density P J g (hc (unB G) w ev ts))).trans_eq (by ac_rfl)
  · exact bot_le

theorem free_canonical (w : PA.KT d) (ev : Fin n → EvT d) (ht : ts ∈ Simp n J) :
    Can J (hc (unB (∅ : Finset (MkB d J))) w ev ts) := by
  let f := fun i => (ts i,(Sum.inl (ev i) : Ac d))
  have hi : Function.Injective f := fun i j e => ht.2.injective (congrArg Prod.fst e)
  simp only [hc,unB,Finset.toList_empty,List.filterMap_nil,List.append_nil]
  refine can_mk (List.nodup_ofFn.mpr hi) ?_ ?_ ?_
  · intro a ha;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha;exact ht.1 i
  · intro a ha;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha;trivial
  · intro a ha b hb hn he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact (hn (congrArg f (ht.2.injective he))).elim

#print axioms above
end FH.CY.GT
