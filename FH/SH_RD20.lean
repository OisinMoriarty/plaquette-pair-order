/-
  The exact D.20 estimate with no residual raw decomposition
  assumption. In the updated definitions the cap order already
  belongs to the admission tests.
-/
import FH.SH_RDirect
import FH.SH_D20c
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

theorem D_20_direct (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (h14 : DR.D_14g A P₀ c Pal Ok) : DR.D_20g A P₀ c Ok :=
  D_20O_true.mp (D_20_raw (cH := 1) (fun _ _ _ _ _ _ _ _ => trivial) one_pos hOkM hfit hnum h14
    (raw_direct hfit hnum hc ht))

#print axioms D_20_direct
end FH.QG.SH
