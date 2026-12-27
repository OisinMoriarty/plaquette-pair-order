/-
FH.Sc7_Lower. Transfer to the actual denominator without the pin loss. The cubic constant depends only on the fixed hopping scale.
-/
import FH.Sc7_Bare
import FH.Tm7_Cancel
import FH.Tm7_Potential
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.Tm7
variable {P : Params} {Q : Box} {lam : Record} {g : ℝ} {y : FHG.Fld}
  {Φ : FHG.MPot} {ext : FHG.ExtM} {ε : ℝ}

def floorC (τ : ℝ) := 84 + cubic (Real.exp 1 * τ) 49

theorem positive (P : Params) : 0 < floorC P.τ := by
  unfold floorC
  exact add_pos (by norm_num) (cubic_pos (mul_pos (Real.exp_pos _) P.hτ) _)

theorem lower [FHGR.U.Item3] (hc : Q.IsCube) (hs : 256 ≤ Q.s) (hw : WellFormed Q lam)
    (p : |P.μ| ≤ 2) (v : |P.ν| ≤ 6) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (he : ∀ x m, Φ ∅ x m = 0) (a : Tm7.norm ε Φ)
    (l : E (-(30 * Q.s^3)) ≤ Tm7.bare P g Q lam) :
    E (-(floorC P.τ * Q.s^3)) ≤ actual P g y (FHG.PhiOnM Φ Q ext []) Q lam := by
  have r : net g Q lam ≤ 1 := pow_le_one₀ (zero_le _) (ENNReal.ofReal_le_one.mpr hg1)
  have k := Tm7.sum p v hw hg hg1 hy (potential hc h0 h1 he a ext)
  have b := sized hc hs
  have e := Tm7.cancel (C:=3 * Q.vol) (B:=limit (boosted P) 49 Q)
    ENNReal.one_ne_top (by rwa [mul_one] : E (-(30 * Q.s^3)) * 1 ≤ Tm7.bare P g Q lam)
    (Y:=actual P g y (FHG.PhiOnM Φ Q ext []) Q lam)
    (fun t => (k t).trans (add_le_add le_rfl (mul_le_mul_right' (mul_le_mul_left' r _) _)))
  rw [mul_one] at e
  refine (E_le ?_).trans e
  have z := limit_le (P:=boosted P) 49 b
  change _ ≤ cubic (Real.exp 1 * P.τ) 49 * _ at z
  unfold floorC
  linarith only [z,size_vol b]

#print axioms lower
end FH.Sc7
