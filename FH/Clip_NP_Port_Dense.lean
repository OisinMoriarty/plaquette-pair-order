/-
Closedness of the selected test when only the low outgoing and high
incoming letters are fixed at the boundary.
-/
import FH.Clip_NP_Port_Change
import FH.Port_Wall
import FH.Clip_NP_Rim_Dense
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Port
open FH.RiskH.Port
open Rim FH.RiskH.Rim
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

theorem converge (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (h : Watch V W)
    (hc : (Tail Y)ᶜ.Countable) (hl : ∀ᶠ n in atTop, Ends V.1 a.1 (b n).1)
    (hG : ∀ z ∈ G, 0 < dep V.1 z.cell)
    (H : Approx Finset.univ Y a b) (G₁ : Finset (MkB d J)) :
    Tendsto (fun m => fill s k hor V G W (extC V.1 (b m).1.1 G₁)) atTop
      (𝓝 (fill s k hor V G W (extC V.1 a.1.1 G₁))) := by
  have m := (Inset.ctx hv hp hor false prev (Inset.all hv hp hor false prev)).kept
  haveI : IsFiniteMeasure (cond s.P s.g V.1 G G₁ a) :=
    m.mx.kfin V G (extC V.1 a.1.1 G₁)
  simp_rw [retained]
  exact Port.exchange s.P s.g (cb_len V) hG (Finset.subset_univ _) H hl G₁ _
    (measured hv hp hor prev h G) (C:=volumeCap d J V.1) ENNReal.ofReal_ne_top
    (bounded hv hp hor prev h G) (fun _ _ u => limit hv hp hor prev h G hc u)

theorem inputs (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (cl : ∀ᶠ n in atTop, Ends V.1 a.1 (b n).1) (H : Approx Finset.univ Y a b) :
    ∀ᶠ m in atTop, Tests.Input s k hor V (extC V.1 (b m).1.1 G₁) G x ρ := by
  refine (cl.and H).mono ?_
  intro m hm
  have a' := Eq.mp (Port.admission s.P s.g (Finset.subset_univ _) hm.2 hm.1 G₁) h.adm
  exact ⟨h.lo,h.hi,a',⟨(b m).1,G₁,rfl⟩,h.mark,h.depth,h.scale,h.bound,h.disj,h.sep⟩

def accessible (V : CbB d J) (a : Ret s.g d J) (G₁ : Finset (MkB d J))
    (P : CbB d J → ExB d J → Prop) : Prop :=
  ∃ (Y : ℕ → Set ℝ) (b : ℕ → Ret s.g d J), (Tail Y)ᶜ.Countable ∧ (∀ᶠ n in atTop, Ends V.1 a.1 (b n).1) ∧
    Approx Finset.univ Y a b ∧ ∀ᶠ m in atTop, P V (extC V.1 (b m).1.1 G₁)

theorem closed (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (prev : ∀ i < k, General.Good s i)
    (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (ct : (Tail Y)ᶜ.Countable) (cl : ∀ᶠ n in atTop, Ends V.1 a.1 (b n).1)
    (H : Approx Finset.univ Y a b)
    (lim : ∀ᶠ m in atTop, rate r s k hor V (extC V.1 (b m).1.1 G₁) G x ρ) :
    rate r s k hor V (extC V.1 a.1.1 G₁) G x ρ := by
  have left := Port.converge hv hp hor prev (watch hv hp hc h) ct cl h.interior H G₁
  have right := Port.converge hv hp hor prev (empty_watch V) ct cl (G:=∅)
    (fun z hz => (Finset.notMem_empty _ hz).elim) H G₁
  simp only [fill,mul_one] at right
  have r := ENNReal.Tendsto.mul_const (b:=ef (exponent s r (countE G) (total ρ))) right
    (.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto left r lim

theorem dense {low : Bool} (hv : s.Valid) (hp : s.Period k d J) (hc : Scales s)
    (prev : ∀ i < k, General.Good s i) {P : CbB d J → ExB d J → Prop}
    (reach : ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
      (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
      Input s k hor V (extC V.1 a.1.1 G₁) G x ρ →
      Quiet (slices low J V.1) a.1 → G ≠ ∅ ∨ 0 < n → Port.accessible V a G₁ P)
    (f : subsetTest P s k hor) : sliced low s k d J hor := by
  intro V a G₁ G n x ρ h hq hn
  obtain ⟨Y,b,ct,cl,H,hp'⟩ := reach V a G₁ G n x ρ h hq hn
  apply Port.closed hv hp hc prev h ct cl H
  exact ((Port.inputs h cl H).and hp').mono fun m u => f V (b m) _ G n x ρ u.1 u.2 hn

end FH.RiskH.NP.Port
#print axioms FH.RiskH.NP.Port.dense
