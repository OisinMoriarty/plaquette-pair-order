/-
The joint law is averaged only after comparison for a fixed convention at each flag.
-/
import FH.CY_GSpace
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

structure Ready (d J : ℕ) [NeZero d] [NeZero J] (ρ₀ ρ₁ : ℝ)
    (a : Fin N → V3) (ρ : Fin N → ℝ) : Prop where
  size : ∀ i, ρ₀ ≤ ρ i ∧ ρ i ≤ ρ₁
  big : ∀ i, 3000 ≤ ρ i
  gap : ∀ i, 200 * ρ i ≤ min (d:ℝ) J
  apart : ∀ i j, i ≠ j → Disjoint (Bl (d:=d) (J:=J) (a i) (16*ρ i)) (Bl (a j) (16*ρ j))

def probes (d J : ℕ) (a : Fin N → V3) (ρ : Fin N → ℝ) (v : Fin N → Cv8) :=
  flags (inside d J ∘ a) ρ (moved d ∘ a) v

theorem Ready.flags (h : Ready d J ρ₀ ρ₁ a ρ) (v : Fin N → Cv8) :
    FHG.FlagsOkT ρ₀ ρ₁ d J (probes d J a ρ v) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact h.size _
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact ⟨(home_mem d (a i).1).1,(home_mem d (a i).1).2,
      (home_mem d (a i).2.1).1,(home_mem d (a i).2.1).2,home_mem J (a i).2.2⟩
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact embedded (r:=ρ i) _ (by linarith [h.big i]) (h.gap i)
  · exact List.pairwise_ofFn.mpr fun i j hij => remote (h.apart i j hij.ne)
  · intro F hF
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF
    exact flag_law _ _ _

theorem charges (d J : ℕ) (a : Fin N → V3) (ρ : Fin N → ℝ) (v : Fin N → Cv8) :
    ((probes d J a ρ v).map fun F => F.r ^ (3/2:ℝ)).sum =
      ∑ i, ρ i ^ (3/2:ℝ) := by
  rw [probes,flags,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Ready.law (h : Ready d J ρ₀ ρ₁ a ρ) (P : Params) (hor : Bool)
    (i : Fin N) (v : Cv8) :
    IsProbabilityMeasure ((pmC d J P hor).law v (a i) (ρ i)) :=
  (lawC v (a i) (h.big i) (h.gap i)).1

#print axioms Ready.flags
end FH.CY.GT
