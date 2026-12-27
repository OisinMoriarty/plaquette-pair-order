/-
FH.Gc7_Marked. Exact density representation with the flag product, unit and skew tests.
-/
import FH.Gc7_Fee
import FH.Gc7_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag}
def marked (rk : FHG.RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot)
    (ext : FHG.ExtM) (Q : Box) (lam : Record) (G : FHG.Graph) (H : ℝ≥0∞) (Fl : List FHG.Flag)
    (e : FHG.Flag) (f : FreeList → ℝ≥0∞) : Density := fun n ev ts =>
  let fl : FreeList := ⟨n,ts,ev⟩
  fee Q G Fl g b *
    ((weight P g b (FHG.PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (FHG.presG Q lam G) ts ev *
       f fl) * test rk P H Q lam G Fl e fl)

theorem total :
    mass Q (marked rk P g b Φ ext Q lam G H Fl e f) =
    FHG.Zw rk P g b Φ ext Q lam G H Fl
      (fun fl => f fl * e.prob rk P H ⟨Q,lam,G,fl,false⟩) := by
  unfold FHG.Zw FHG.ZG FHG.kernelF
  rw [← mul_assoc]
  change _ = fee Q G Fl g b * _
  simp only [mass,← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ (fee_ne _ _ _ _ _)]
  refine lintegral_congr fun ts => ?_
  simp only [marked,test]
  ring

theorem total_ref :
    mass Q (marked rk P g b Φ ext Q lam G H Fl e (fun _ => 1)) =
    FHG.Zw rk P g b Φ ext Q lam G H Fl
      (fun fl => e.prob rk P H ⟨Q,lam,G,fl,false⟩) := by
  rw [total]
  simp only [one_mul]
#print axioms total
#print axioms total_ref
end FH.Gc7
