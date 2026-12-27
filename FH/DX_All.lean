/-
FH.DX_All: Theorems D.14, D.17, D.19 and Lemmas D.17″, D.20 in the repaired forms, from the complete list of named assumptions that is left. `k₀` and `D_f⁰` come from
D.14. Lemmas D.16(i) and D.17′ may use D.14 (their proofs do), so they are assumed in the form "D.14 implies …".
-/
import FH.DX_D14c
import FH.DX_OpA2
import FH.DX_Grid17
import FH.DX_OpB
import FH.DX_D17pp
import FH.DX_D20
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- side condition of a run at the `k₀` of D.14 -/
abbrev OkAt (G14 : State → ℕ → Prop) (c : DConst) (k Df0 : ℝ) : State → ℝ → Prop := DR.WorkingOk (Tori G14 (c.kk k)) (c.kk k) Df0

/-- the assumptions left for Theorem D.14 -/
structure Asm14 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  cP : ∃ qP, CPis c qP
  d7 : D7c P₀ c Pal
  loc : Core_loc P₀ c Pal
  d8A : D_8A P₀ c Pal
  split8 : Core_split8 P₀ c Pal
  d8' : D_8'_19 P₀ c Pal
  d12 : ∀ k, KOk P₀ c k → D_12 A G14 P₀ (c.kk k)
  shellB : Core_shellB A G14 P₀ c Pal
  cell : D_10_13 A G14 P₀ c
  d15 : D_15 (20 * P₀.σ)
  fill : Core_fill14 P₀ c Pal

/-- the further assumptions left for Theorem D.17 -/
structure Asm17 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  field : Field17
  d16 : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) →
    ∃ cper > 0, ∃ C₃ Cq, D_16_ig A P₀ (c.kk k) (OkAt G14 c k Df0) cper C₃ Cq
  d17' : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) → DR.D_17'v A P₀ (c.kk k) (OkAt G14 c k Df0)
  shell17 : ∀ k Df0, KOk P₀ c k → Core_shell17 A P₀ (c.kk k) Pal (OkAt G14 c k Df0)
  ports : ∀ k Df0, KOk P₀ c k → Grid_ports A P₀ (c.kk k) Pal (OkAt G14 c k Df0)

/-- the further assumptions left for Theorem D.19 -/
structure Asm19 (P₀ : Params) (c : DConst) : Prop where
  e157 : E_15_7
  d18 : ∀ k, KOk P₀ c k → D_18v P₀ (c.kk k)
  place : ∀ k, KOk P₀ c k → Core_placement P₀ (c.kk k)

/-- the further assumptions left for Lemma D.20 (it does not use D.17) -/
structure Asm20 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  d18 : ∀ k, KOk P₀ c k → D_18v P₀ (c.kk k)
  coarse : ∀ k Df0, KOk P₀ c k → Core_coarse20 A P₀ (c.kk k) Pal (OkAt G14 c k Df0)

/-- **D.14, D.17″, D.17, D.19 and D.20 from the assumptions left**, with one `k₀` and one `D_f⁰`. -/
theorem partD (h14 : Asm14 A G14 P₀ c Pal) : ∃ k, KOk P₀ c k ∧ ∃ Df0,
    DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧
    (Asm17 A G14 P₀ c Pal → DR.D_17''g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) ∧ DR.D_17g A P₀ (c.kk k) (OkAt G14 c k Df0) ∧
      (Asm19 P₀ c → DR.D_19g A P₀ (c.kk k) (OkAt G14 c k Df0))) ∧
    (Asm20 A G14 P₀ c Pal → DR.D_20g A P₀ (c.kk k) (OkAt G14 c k Df0)) := by
  have hA := OpA_of_citations h14.d8A h14.split8
  obtain ⟨k, hk, Df0, h⟩ := (D_14_of_citations h14.cP h14.d7 h14.loc hA (OpB_of_citations h14.d8' h14.d12 h14.shellB) h14.cell h14.d15 h14.fill).toDR
  have hOkM : ∀ S D, OkAt G14 c k Df0 S D → DR.MeasOk S.Φ := fun S D hO => hO.meas
  have hA1 := DR.opA1_of hA hk
  obtain ⟨cH, hcH, C₁, Cρ, h8⟩ := h14.d8'.at
  refine ⟨k, hk, Df0, h, fun h17 => ?_, fun h20 => D_20g_of_citations hcH hOkM h (h8 k hk) hA1 (h20.d18 k hk) (h20.coarse k Df0 hk)⟩
  obtain ⟨cper, hcper, C₃, Cq, h16⟩ := h17.d16 k Df0 hk h
  have hpp := D_17''g_of_citations hcH (c := c.kk k) h14.cP hOkM h (h8 k hk) hA1 ⟨cper, hcper, C₃, Cq, h16⟩ (h17.d17' k Df0 hk h) (h17.shell17 k Df0 hk)
  have h17g := DR.D_17g_of1 hOkM h hpp (DR.D8'v_of h14.d8' hk) hA1 (Core_grid17v_of hcper h16 h17.field (h17.ports k Df0 hk))
  exact ⟨hpp, h17g, fun h19 => D_19g_of_citations hcper hOkM h16 h19.e157 (h19.d18 k hk) h17g (h19.place k hk)⟩

#print axioms partD
end FH
