/-
Closedness at any fixed reserve. A proposed realization class must supply
both one-sided endpoint tests and may discard at most countably many times
for the generated lower terms.
-/
import FH.Clip_NP_Rim_Close
import FH.Clip_NP_Glass_Close
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Lens FH.RiskH.Lens FH.RiskH.General
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {a' : Ret s.g d J} {Q : Box} {D X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)} {r : ℝ}
open Marked (countE)
open Tests (Input Scales total)

theorem closed (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (prev : ∀ i < k, General.Good s i)
    (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (ct : (Tail Y)ᶜ.Countable) (cl : Clear J V.1 (Tail Y))
    (H : Approx Finset.univ Y a b)
    (lim : ∀ᶠ m in atTop, rate r s k hor V (extC V.1 (b m).1.1 G₁) G x ρ) :
    rate r s k hor V (extC V.1 a.1.1 G₁) G x ρ := by
  have left := converge hv hp hor prev (watch hv hp hc h) ct cl h.interior H G₁
  have right := converge hv hp hor prev (empty_watch V) ct cl (G:=∅)
    (fun z hz => (Finset.notMem_empty _ hz).elim) H G₁
  simp only [fill,mul_one] at right
  have r := ENNReal.Tendsto.mul_const (b:=ef (exponent s r (countE G) (total ρ))) right
    (.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto left r lim

def subsetTest (P : CbB d J → ExB d J → Prop) (s : Data) (k : ℕ) (hor : Bool) : Prop :=
  ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
    (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
    Input s k hor V (extC V.1 a.1.1 G₁) G x ρ →
    P V (extC V.1 a.1.1 G₁) → G ≠ ∅ ∨ 0 < n →
      rate (1/10) s k hor V (extC V.1 a.1.1 G₁) G x ρ

theorem dense {low : Bool} (hv : s.Valid) (hp : s.Period k d J) (hc : Scales s)
    (prev : ∀ i < k, General.Good s i) {P : CbB d J → ExB d J → Prop}
    (reach : ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
      (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
      Input s k hor V (extC V.1 a.1.1 G₁) G x ρ →
      Quiet (slices low J V.1) a.1 → G ≠ ∅ ∨ 0 < n → accessible V a G₁ P)
    (f : subsetTest P s k hor) : sliced low s k d J hor := by
  intro V a G₁ G n x ρ h hq hn
  obtain ⟨Y,b,ct,cl,H,hp'⟩ := reach V a G₁ G n x ρ h hq hn
  apply closed hv hp hc prev h ct cl H
  exact ((inputs h cl H).and hp').mono fun m u => f V (b m) _ G n x ρ u.1 u.2 hn

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.dense
