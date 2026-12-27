/-
FH.Fp21_Parent. Restriction of the case with the pressure fixed by the parent.
-/
import FH.Fp21_Gain
import FH.SH_KScale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

/-- The price remains fixed at the parent scale. -/
def sub (Y : Fixd) (c : Case) (s : ℝ) := c.at (er (lifted Y c)) (er (lifted Y c)) s

def volumeRate (c : Case) := (c.D ^ (-c.P.γ))^2

def Small (Y : Fixd) (z : Fin 3 → ℝ) (a : ℝ) :=
  0 < a ∧ 2*a ≤ 1 ∧ n3 z ≤ (2*a)^(-Y.P₀.γ)

theorem n3_scale (hd : 0 ≤ c.D) : n3 (scale c z) = c.D ^ (-c.P.γ) * n3 z := by
  let t := c.D^(-c.P.γ)
  have ht : 0 ≤ t := Real.rpow_nonneg hd _
  unfold n3
  rw [show ∑ i, scale c z i ^ 2 = t ^ 2 * ∑ i, z i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [V22.scale,mul_pow],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]

theorem sub_g (hd : 0 ≤ c.D) : (sub Y c s).g = Real.exp (-(lifted Y c)) := by
  change gOf (er (lifted Y c)) = _
  rw [gOf,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (show 0 ≤ lifted Y c from Real.rpow_nonneg hd _)]

theorem sub_prior (hy : FixOk Y) (h : FH.U.SPriorv rk Y a c) (hs : s ≤ c.D) :
    FH.U.SPriorv rk Y a (sub Y c s) := by
  have hg : 0 ≤ 1 - Y.cgap := by linarith [hy.gap.2.trans (min_le_right _ _)]
  have le := mul_le_mul_of_nonneg_left hs hg
  exact ⟨⟨h.old.same,h.old.std,h.old.par,h.old.c11,fun v p q => h.old.F v p (q.trans le),
    fun v p q => h.old.P v p (q.trans le),fun v p q => h.old.L v p (q.trans le),
    fun v p q => h.old.d4 v p (q.trans le)⟩,fun v p q => h.F v p (q.trans le),h.df⟩

theorem fitting (hy : FixOk Y) (h : FH.U.SPriorv rk Y a c) (hs : 1 ≤ s) (hu : s ≤ c.D) :
    Fitted rk Y a (sub Y c s) := by
  have hd := hs.trans hu
  have hx : 0 < Y.P₀.ξ₁ := by linarith [hy.g11.1,hy.g11.2.2.2.2.2.1]
  have hm := h.old.same
  have hp : 0 < lifted Y c := Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) _
  refine ⟨sub_prior hy h hu,?_,⟨?_,le_rfl⟩,ENNReal.ofReal_ne_zero_iff.mpr hp,hs⟩
  · change er (cstar c.P * s^c.P.ξ₁) ≤ er (c.D^Y.κ₁)
    rw [same_ξ hm,same_cstar hm]
    apply ENNReal.ofReal_le_ofReal
    have nn : 0 ≤ s := by linarith
    exact (mul_le_of_le_one_left (Real.rpow_nonneg nn _) (FH.QG.SH.Gauge.cstar_le hy)).trans
      ((Real.rpow_le_rpow nn hu hx.le).trans (Real.rpow_le_rpow_of_exponent_le hd hy.g5.1.le))
  · change er (1 - s^(-c.P.δ)) * er (lifted Y c) ≤ er (lifted Y c)
    apply mul_le_of_le_one_left (zero_le _)
    exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.rpow_nonneg (by linarith) _))

#print axioms fitting
end FH.Fp21
