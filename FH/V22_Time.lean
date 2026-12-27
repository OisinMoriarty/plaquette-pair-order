/- The time axis is partitioned exactly. -/
import FH.V22_Normal
import FH.SH_PInput
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

theorem taxis (t : ℝ) (h : (n+1:ℝ)*d = D) (hd : 1 ≤ d) :
    ∃ S, AxR (Finset.range (n+1)) (left t d) (fun _ => d) t D S := by
  have u : Seg D d n := ⟨by linarith,h.le,by linarith⟩
  have eq : width D d n = fun _ => d := by
    funext i
    unfold width
    split_ifs <;> linarith
  simpa only [eq] using axisT u t hd

#print axioms taxis
end FH.V22
