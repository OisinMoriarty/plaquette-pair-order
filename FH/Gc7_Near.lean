/-
FH.Gc7_Near. Compare the marked densities up to the chosen event cutoff, retaining the same placement tests.
-/
import FH.Gc7_Marked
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
variable {e : FHG.Flag} {U : FHG.MPot}
theorem charge_alg {f f' z x : ℝ≥0∞} (hf : f * E S ≤ f') (hz : z ≤ E (C+S+t) * x)
    (ht : t ≤ 1) (p : ℝ≥0∞) :
    f * (z*p) ≤ E (C+1) * (f' * (x*1*p)) := by
  rw [mul_one]
  refine (mul_le_mul_left' (mul_le_mul_right' (hz.trans
    (mul_le_mul_right' (E_le (show C+S+t ≤ C+1+S by linarith)) x)) p) f).trans ?_
  refine le_trans ?_ (mul_le_mul_left' (mul_le_mul_right' hf (x*p)) _)
  rw [BP.E_add]
  exact le_of_eq (by ring)

theorem fewer (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/24) (hr : FHGR.RkCh rk)
    (hg : FHG.GraphOk Q G)
    (h : Change Q lam.wlo lam.whi (FHG.presG Q lam G) (FHG.PhiOnM Φ Q ext G.marks)
      (FHG.PhiOnM U Q ext G.marks) (FHG.nSrc Q G) C)
    (a : y.nm * (10*R + 8*Q.vol) ≤ 1) (g : ℝ) (H : ℝ≥0∞) (Fl : List FHG.Flag)
    (e : FHG.Flag) :
    mass Q (small R (marked rk P g y.vec Φ ext Q lam G H Fl e (FHG.skewF y))) ≤
    E (C+1) * mass Q (marked rk P (g*Real.exp 1) 0 U ext Q lam (FHGR.lowG G) H Fl e (fun _ => 1)) := by
  apply mass_le (pres := FHG.presG Q lam G)
  intro n ev ts he hs
  by_cases hn : (n:ℝ) ≤ R
  swap
  · rw [small,if_neg hn]; exact zero_le _
  rw [small,if_pos hn]
  simp only [marked,same hr]
  exact charge_alg (fee_cut hg hy Fl g)
    (prices hν (le_trans hy (by norm_num)) h he hs ev g).1 (drop_le a hn) _
#print axioms fewer
end FH.Gc7
