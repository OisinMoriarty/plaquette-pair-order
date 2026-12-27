/-
Realization on simple histories follows from positive marked mass. An
arbitrary presenting history might have tied free clocks, so we pick
one produced under the kernel itself instead.
-/
import FH.Clip_NP_Glass_Target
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


theorem choose {P : Params} {g : ℝ}
    (h : CN.Realized (pmC d J P hor) V e) (hs : good g e)
    (hi : ∀ z ∈ G, 0 < dep V.1 z.cell) (hn : kerC P g V.1 G e ≠ 0) :
    ∃ (a : Ret g d J) (G₁ : Finset (MkB d J)), extC V.1 a.1.1 G₁ = e := by
  obtain ⟨u,W,hu⟩ := h
  haveI : NeZero (kerC P g V.1 G e) := ⟨hn⟩
  have h₁ : ∀ᵐ v ∂kerC P g V.1 G e, v ∈ chosen g d J :=
    (cover g d J P hor).ker_ae hs V G
  have h₂ := glueC (P:=P) (g:=g) V G W e hi
  obtain ⟨a,t,p⟩ := (h₁.and h₂).exists
  exact ⟨⟨a,t⟩,G ∪ W,p u hu⟩

def query (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  ∀ (V : CbB d J) (a : Ret s.g d J) (G₁ G : Finset (MkB d J))
    (n : ℕ) (x : Fin n → FHG.V3) (ρ : Fin n → ℝ),
    Tests.Input s k hor V (extC V.1 a.1.1 G₁) G x ρ →
      target s k hor V (extC V.1 a.1.1 G₁) G x ρ

theorem direct :
    Part.C12On (s.M d J hor) (good s.g) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl ↔ query s k d J hor := by
  constructor
  · intro f V a G₁ G n x ρ h
    exact f V _ (Fine.ext a.2 _ _) h.lo h.hi h.adm h.adm.2.1 G n x ρ h.mark h.depth h.scale
      h.bound h.disj h.sep
  · intro f V e hs h1 h2 ha _ G n x ρ hm hd hr hx hj hp
    change CbB d J at V
    change ExB d J at e
    change Finset (MkB d J) at G
    have hi : ∀ z ∈ G, 0 < dep V.1 z.cell := fun z hz =>
      (show 0 < V.1.s / 6 by linarith [V.2.2.1]).trans_le (hd z hz).2
    by_cases hn : (s.M d J hor).ker s.g V G e = 0
    · rw [hn,lintegral_zero_measure]
      exact zero_le _
    have he : CN.Realized (s.M d J hor) V e :=
      by_contra fun h => hn (Marked.inactive hor ha.1 hi h s.g)
    obtain ⟨a,G₁,heq⟩ := choose (g:=s.g) (P:=s.P) (hor:=hor) (V:=V) he hs hi hn
    rw [← heq]
    rw [← heq] at ha he
    exact f V a G₁ G n x ρ ⟨h1,h2,ha,he,hm,hd,hr,hx,hj,hp⟩

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.direct
