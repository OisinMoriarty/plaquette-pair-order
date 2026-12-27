/-
At an active generation the real field cutoff in Part G is at most
half the analytic radius. The scale threshold may depend on c.cs.
-/
import FH.E8_Vol
import FH.CN_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E8
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17

theorem delta {c : Cst} (hc : c.Ok) {R₀ L M : ℝ} (hr : 1 ≤ R₀)
    (hcs : 2 / c.cs ≤ R₀) (hl : 0 < L) (i : ℕ) (hi : c.Rj R₀ i ≤ L^M) :
    L ^ (-11 * M) ≤ c.del R₀ (i+1) / 2 := by
  have cs := hc.s.1
  have r := FH.R6.Rj0 hc hr i
  have a := hcs.trans ((FH.R6.Rj_ge0 hc hr i).trans hi)
  rw [div_le_iff₀ cs] at a
  have e : L ^ (-11 * M) = (1:ℝ) / (L^M)^11 := by
    rw [show -11 * M = -(M * ((11:ℕ):ℝ)) by norm_num;ring, Real.rpow_neg hl.le, Real.rpow_mul hl.le,
      Real.rpow_natCast, one_div]
  rw [e,show c.del R₀ (i+1) = c.cs / c.Rj R₀ i ^ 10 from rfl,div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (L^M)^10 * 2 := by rw [one_mul]; gcongr
    _ ≤ (L^M)^10 * (L^M * c.cs) := by gcongr
    _ = _ := by ring

def Increment [FHGR.U.Item3] (rk : FHG.RankRule) (M : FHG.Model) : Prop :=
  ∀ (ε Clow : ℝ), 0 < ε → 0 < Clow → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr,
  ∀ q : Par, q.Ok F t → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ) (y h : FHG.Fld), 1 ≤ S → InI M F q S μ →
    FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 → i < Jd F q S →
    y.nm ≤ Real.log (2+S)^(-11 * F.M) → h.nm ≤ Real.log (2+S)^(-11 * F.M) →
    (∀ k ≤ i, FHGR.U.LC rk M F q μ m k g (q.Λ + 1) 1 Clow) →
    ∀ ω mk (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) →
    ∑ X ∈ T, |sec (fun Y => M.pref F q μ (i+1) Y g) y h X ω mk -
         sec (fun Y => M.pref F q μ i Y g) y h X ω mk| ≤
      ε / 2 * (1/2)^i * h.nm^2
end FH.E8
#print axioms FH.E8.delta
