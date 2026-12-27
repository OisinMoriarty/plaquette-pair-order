/-
FH.X_PartD: D.14, D.17″, D.17, D.19, D.20 using the corrected shell bounds for Operation B, D.17 and D.20.
No axioms, no `sorry`.
-/
import FH.X_D14
import FH.X_OpA
import FH.X_OpB
import FH.X_Grid17
import FH.X_D17pp
import FH.X_D20
import FH.R8_Shell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- the assumptions left for Theorem D.14 -/
structure Asm14R (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  cP : ∃ qP, CPis c qP
  d7 : D7c P₀ c Pal
  loc : Core_loc P₀ c Pal
  opA : OpA_19 P₀ c Pal
  d8' : D_8'_c P₀ c Pal
  fit : Pal.Fits P₀.B
  slots : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N
  opB : OpB A G14 P₀ c Pal
  cell : D_10_13 A G14 P₀ c
  d15 : D_15 (20 * P₀.σ)
  fill : Core_fill14 P₀ c Pal

/-- the further assumptions left for Theorem D.17 -/
structure Asm17 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  field : Field17
  d16 : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) →
    ∃ cper > 0, ∃ C₃ Cq, D_16_ig A P₀ (c.kk k) (OkAt G14 c k Df0) cper C₃ Cq
  d17' : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) → D_17'c A P₀ (c.kk k) (OkAt G14 c k Df0)
  shell17 : ∀ k Df0, KOk P₀ c k → Core_shell17 A P₀ (c.kk k) Pal (OkAt G14 c k Df0)

/-- **D.14, D.17″, D.17, D.19 and D.20 from the assumptions left**, with one `k₀` and one `D_f⁰`. -/
theorem partDR (h14 : Asm14R A G14 P₀ c Pal) : ∃ k, KOk P₀ c k ∧ ∃ Df0,
    DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧
    (Asm17 A G14 P₀ c Pal → DR.D_17''g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧ DR.D_17g A P₀ (c.kk k) (OkAt G14 c k Df0) ∧
      (Asm19 P₀ c → DR.D_19g A P₀ (c.kk k) (OkAt G14 c k Df0))) ∧
    DR.D_20g A P₀ (c.kk k) (OkAt G14 c k Df0) := by
  have hA := h14.opA
  obtain ⟨k, hk, Df0, h⟩ := (D_14_of_citations h14.cP h14.d7 h14.loc hA h14.opB h14.cell h14.d15 h14.fill).toDR
  have hOkM : ∀ S D, OkAt G14 c k Df0 S D → DR.MeasOk S.Φ := fun S D hO => hO.meas
  have hA1 := DR.opA1_of hA hk
  obtain ⟨cH, hcH, C₁, Cρ, h8⟩ := h14.d8'.at
  refine ⟨k, hk, Df0, h, fun h17 => ?_, FH.R8.from_shell20 hcH hOkM h14.fit h14.slots h (h8 k hk)⟩
  obtain ⟨cper, hcper, C₃, Cq, h16⟩ := h17.d16 k Df0 hk h
  have hpp := D_17''g_of_citations hcH (c := c.kk k) h14.cP hOkM h (h8 k hk) hA1 ⟨cper, hcper, C₃, Cq, h16⟩ (h17.d17' k Df0 hk h) (h17.shell17 k Df0 hk)
  have h17g := FH.R8.from_shell17 hcH hOkM h14.fit h14.slots h hpp (h8 k hk) hcper h16 h17.field
  exact ⟨hpp, h17g, fun h19 => D_19g_of_citations hcper hOkM h16 h19.e157 (h19.d18 k hk) h17g (h19.place k hk)⟩


#print axioms partDR
end FH.X
