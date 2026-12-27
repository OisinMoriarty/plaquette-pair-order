/-
Absolute continuity excludes free times at integer seams and at all prescribed times, and at zero rate excludes free pins.
-/
import FH.CY_GPath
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

def FreshClock (G : Finset (MkB d J)) (ts : Fin n → ℝ) :=
  (∀ i (z : ℤ), ts i ≠ z) ∧ ∀ i a, a ∈ unB G → ts i ≠ a.1

def Allow (g : ℝ) (ev : Fin n → EvT d) :=
  g = 0 → ∀ i, (ev i).1.isPin = false

structure Regular (g : ℝ) (G : Finset (MkB d J)) (ev : Fin n → EvT d)
    (ts : Fin n → ℝ) : Prop where
  simp : ts ∈ Simp n J
  free : FreshClock G ts
  pins : Allow g ev

omit [NeZero d] [NeZero J] in
theorem fresh_clock (G : Finset (MkB d J)) (n : ℕ) :
    ∀ᵐ ts : Fin n → ℝ ∂volume.restrict (Simp n J), FreshClock G ts := by
  let T := Set.range (fun z : ℤ => (z:ℝ))
  let R := Set.range (fun i : Fin (unB G).length => ((unB G).get i).1)
  have ht : (T ∪ R).Countable := (Set.countable_range _).union (Set.countable_range _)
  refine ae_restrict_of_ae ((FH.HX.Sh.ne_ae' ht).mono ?_)
  intro ts hts
  refine ⟨fun i z h => hts i (Or.inl ⟨z,h.symm⟩),?_⟩
  intro i a ha he
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
  exact hts i (Or.inr ⟨j,he.symm⟩)

theorem paid_pins (h : density P J g (hc (unB G) w ev ts) ≠ 0) : Allow g ev := by
  intro he i
  subst g
  by_contra hp
  have hv : amplitude P 0 (ev i).1 = 0 := by
    generalize (ev i).1 = a at hp ⊢
    cases a with
    | pin => simp [amplitude]
    | move => contradiction
  apply h
  rw [density,amplitude_eq,Finset.prod_eq_zero (Finset.mem_univ i) hv,zero_mul,zero_mul]
  exact ENNReal.ofReal_zero

#print axioms fresh_clock
#print axioms paid_pins
end FH.CY.GT
