/-
Admissibility survives the comparison, so the exact C12 input can be
passed from any sufficiently dense class of exterior displays to all
simple exteriors. This holds with no loss in either charge, and uses
only the earlier stages. The density of a given class is a separate
claim, deliberately exposed here.
-/
import FH.Clip_NP_Glass_Simple
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

variable {G₁ : Finset (MkB d J)}
theorem inputs (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (cl : Clear J V.1 (Tail Y)) (H : Approx Finset.univ Y a b) :
    ∀ᶠ m in atTop, Tests.Input s k hor V (extC V.1 (b m).1.1 G₁) G x ρ := by
  refine ((later cl).and H).mono ?_
  intro m hm
  have a' := Eq.mp (admission s.P s.g hm.1 (Finset.subset_univ _) hm.2 G₁) h.adm
  exact ⟨h.lo,h.hi,a',⟨(b m).1,G₁,rfl⟩,h.mark,h.depth,h.scale,h.bound,h.disj,h.sep⟩

def accessible (V : CbB d J) (a : Ret s.g d J) (G₁ : Finset (MkB d J))
    (P : CbB d J → ExB d J → Prop) : Prop :=
  ∃ (Y : ℕ → Set ℝ) (b : ℕ → Ret s.g d J), (Tail Y)ᶜ.Countable ∧ Clear J V.1 (Tail Y) ∧
    Approx Finset.univ Y a b ∧ ∀ᶠ m in atTop, P V (extC V.1 (b m).1.1 G₁)

def here (s : Data) (k : ℕ) (hor : Bool) (P : CbB d J → ExB d J → Prop) : Prop :=
  ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
    (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
    Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ → P V (extC V.1 a.1.1 G₁) →
      target s k hor V (extC V.1 a.1.1 G₁) G x ρ

theorem closure (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (prev : ∀ i < k, General.Good s i) {P : CbB d J → ExB d J → Prop}
    (f : here s k hor P)
    (h : Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ)
    (reach : accessible V a G₁ P) :
    target s k hor V (extC V.1 a.1.1 G₁) G x ρ := by
  obtain ⟨Y,b,ct,cl,H,dense⟩ := reach
  apply closed hv hp hc prev h ct cl H
  exact ((inputs h cl H).and dense).mono fun m u => f V (b m) _ G n x ρ u.1 u.2

theorem dense (hv : s.Valid) (hp : s.Period k d J) (hc : Tests.Scales s)
    (prev : ∀ i < k, General.Good s i) (P : CbB d J → ExB d J → Prop)
    (reach : ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J)) (n : ℕ)
      (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
      Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ → accessible V a G₁ P) :
    Part.C12On (s.M d J hor) (good s.g) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl ↔ here s k hor P := by
  rw [direct]
  exact ⟨fun f V a G₁ G n x ρ h _ => f V a G₁ G n x ρ h,
    fun f V a G₁ G n x ρ h => closure hv hp hc prev f h (reach V a G₁ G n x ρ h)⟩

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.dense
