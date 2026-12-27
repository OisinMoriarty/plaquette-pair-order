/-
FH.R8_Shell. Both graded shell arguments require support and measurability.
The support assumption is supplied separately on each run by StateOk.
RootTests and MOk in D8atc already carry the R7 cap and support conditions.
-/
import FH.SH_D17
import FH.SH_D20c
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.QG.SH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}
variable {cH C₁ Cρ : ℝ}

def suppOk (Ok : State → ℝ → Prop) := fun S D => Ok S D ∧ Supp S.Φ

theorem supp14 (h : D_14g A P₀ c Pal Ok) : D_14g A P₀ c Pal (suppOk Ok) := by
  obtain ⟨L, hL, a⟩ := h
  exact ⟨L, hL, fun S D hs p ho => a S D hs p ho.1⟩

theorem supp17pp (h : D_17''g A P₀ c Pal Ok) : D_17''g A P₀ c Pal (suppOk Ok) := by
  intro Mv hm e he
  obtain ⟨δ, hδ, a⟩ := h Mv hm e he
  exact ⟨δ, hδ, fun R hR => a R (fun i => (hR i).1)⟩

theorem from_shell17 {cper C₃ Cq : ℝ}
    (hcH : 0 < cH) (hM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B^2+16) ≤ Pal.N)
    (h14 : D_14g A P₀ c Pal Ok) (hpp : D_17''g A P₀ c Pal Ok)
    (h8 : FH.X.D8atc P₀ c Pal cH C₁ Cρ)
    (hcp : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq)
    (hf : Field17) : D_17g A P₀ c Ok := by
  have d16 : D_16_ig A P₀ c (suppOk Ok) cper C₃ Cq :=
    fun R hR => h16 R (fun i => (hR i).1)
  have hs : D_17g A P₀ c (suppOk Ok) := D_17O_true.1
    (D_17_S hcH (fun _ _ h => hM _ _ h.1) (fun _ _ h => h.2)
      fit slots (supp14 h14) (supp17pp hpp) (D8atO.of h8) hcp d16 hf)
  exact fun R hR => hs R (fun i => ⟨hR i, (R.ok i).supp⟩)

theorem from_shell20 (hcH : 0 < cH) (hM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B^2+16) ≤ Pal.N)
    (h14 : D_14g A P₀ c Pal Ok) (h8 : FH.X.D8atc P₀ c Pal cH C₁ Cρ) :
    D_20g A P₀ c Ok := by
  have hs : D_20g A P₀ c (suppOk Ok) := D_20O_true.1
    (D_20_S (fun _ _ _ _ _ _ _ _ => trivial) hcH (fun _ _ h => hM _ _ h.1) (fun _ _ h => h.2)
      fit slots (supp14 h14) (D8atO.of h8))
  exact fun R hR => hs R (fun i => ⟨hR i, (R.ok i).supp⟩)

end FH.R8
#print axioms FH.R8.from_shell17
#print axioms FH.R8.from_shell20
