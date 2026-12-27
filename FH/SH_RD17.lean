/-
  The D.17 reduction with no residual raw decomposition hypothesis.
  It retains the separate bulk, approximation and density inputs.
-/
import FH.SH_RDirect
import FH.SH_D17
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

theorem D_17_direct {cper C₃ Cq : ℝ} (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (h14 : DR.D_14g A P₀ c Pal Ok) (h17 : DR.D_17''g A P₀ c Pal Ok)
    (hcper : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (hF : Field17) :
    DR.D_17g A P₀ c Ok :=
  D_17O_true.mp (D_17_raw (cH := 1) one_pos hOkM hfit hnum h14 h17
    (raw_direct hfit hnum hc ht) hcper h16 hF)

#print axioms D_17_direct
end FH.QG.SH
