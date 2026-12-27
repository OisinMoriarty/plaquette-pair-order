/-
Transport each trial using its own spatial residue. The flag charges are assessed after that fixed choice.
-/
import FH.CY_GWire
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

def Across (rk : FHG.RankRule) (P : Params) (g : ℝ) (G : Finset (MkB d J))
    (Γ : FHG.Graph) : Prop :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
  ∀ a r, 3000 ≤ r → 200*r ≤ min (d:ℝ) J → Separated G a r → ∀ v,
    Walls a (inside d J a) r v (moved d a v) P g (FHG.THist.rec' (trial d J w Γ ts ev) rk)
      G ⟨_,k⟩

def Expense (P : Params) (f : FHG.Fld) (Φ : FHG.MPot) (G : Finset (MkB d J))
    (Γ : FHG.Graph) (A : HB d J → ℝ≥0∞) :=
  ∀ w n (ev : Fin n → EvT d) ts, ts ∈ Simp n J →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
    A ⟨_,k⟩ ≤ er (Real.exp ((heads G).card/2:ℝ)) *
      total P f J (hc (unB G) w ev ts) (energy Φ (trial d J w Γ ts ev))

def flagsWeight (rk : FHG.RankRule) (P : Params) (g : ℝ) (L : List FHG.Flag)
    (h : FHG.THist) := (L.map fun F => F.probR P (FHG.Hof g) (h.rec' rk)).prod

theorem phase (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (w : Across rk P g G Γ) (y : Expense P f Φ G Γ A) (q : Ready d J ρ₀ ρ₁ a ρ)
    (m : ∀ i, Separated G (a i) (ρ i)) (v : Fin N → Cv8) :
    Above P f Φ d J G Γ (fun ω => A ω * missAll 𝓜 g a ρ G v ω)
      (flagsWeight rk P g (probes d J a ρ v)) ((heads G).card/2) := by
  intro α n ev ts ht k b
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul' (y α n ev ts ht k b) ?_
  rw [flagsWeight,probes,flags,List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_le_prod' fun i _ => ?_
  exact miss_le (q.big i) (q.gap i) (accepted_meas hM G _)
    (lifts_of_walls hor (q.big i) (q.gap i) (m i)
      (w α n ev ts ht k b _ _ (q.big i) (q.gap i) (m i) (v i)))

#print axioms phase
end FH.CY.GT
