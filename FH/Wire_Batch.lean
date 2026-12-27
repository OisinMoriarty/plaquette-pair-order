/-
A primitive configuration in the actual starting family. Nonzero entry
conditions follow from the coefficient without any typical-time hypothesis.
-/
import FH.Wire_Letter
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}

structure Batch (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] where
  Z : Finset (Sl d × Fin J)
  ω : (Ysy b ε hor d).Ω
  χ : Bool
  cfg : PB.cfg b ε hor d J Z ω
  nz : ∀ k, sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor)
    (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 ≠ 0

namespace Batch
variable (B : Batch b ε hor d J)
abbrev I := Fin B.ω.1.1
abbrev X (k : B.I) : Finset (Sl d) := (Ysy b ε hor d).X (B.ω.1.2.1 k).1
abbrev a (k : B.I) : Sl d → b.Λ := (B.ω.1.2.1 k).2.1
abbrev c (k : B.I) : Sl d → b.Λ := (B.ω.1.2.1 k).2.2
abbrev s (k : B.I) : ℤ := (B.ω.1.2.1 k).1.src
abbrev t (k : B.I) : Time J := ⟨B.ω.2 k,B.cfg.2.1.1 k⟩
abbrev lev (k : B.I) := tj J (lvl B.χ (B.t k).1)
abbrev A (k : B.I) (x : Sl d) : MkB d J :=
  .un x (B.t k) (b.prox (B.a k x)) (b.prox (B.c k x)) (B.s k)
abbrev G := kept b ε hor B.Z B.ω B.χ
abbrev H := heads B.G
abbrev dt (k : B.I) (x : Sl d) := trueChange b (B.a k x) (B.c k x) (B.s k)
abbrev dp (k : B.I) (x : Sl d) := proxy (b.prox (B.a k x)) (b.prox (B.c k x)) (B.s k)
abbrev gap (k : B.I) (x : Sl d) := excess b (mask (Y:=Ysy b ε hor d) (B.c k x)) -
  excess b (mask (Y:=Ysy b ε hor d) (B.a k x))
abbrev S (k : B.I) (x : Sl d) := max 1 (B.dp k x).1.natAbs
abbrev R (k : B.I) := flw d (B.X k) (fun x => (B.dt k x).1) + (B.X k).card - 1
abbrev read (x : Sl d) (j : Fin J) := stt (Y:=Ysy b ε hor d) B.ω (rdt J B.χ j) x
abbrev V (x : Sl d) (j : Fin J) := if B.read x j = none then 0 else
  max 1 (Dfl b (B.read x j)).natAbs

omit [NeZero J] in
theorem connected (k : B.I) : FH.PE.CnX (nbS d) (B.X k) :=
  conn (d:=d) (l:=(B.ω.1.2.1 k).1) (B.nz k)

omit [NeZero J] in
theorem off (k : B.I) (x : Sl d) (hx : x ∉ B.X k) : B.gap k x = 0 := by
  obtain ⟨h₁,h₂⟩ := B.cfg.1.off k x hx
  change B.a k x = b.lab .e at h₁
  change B.c k x = b.lab .e at h₂
  rw [gap,h₁,h₂,sub_self]
end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.connected

