/- Uniformly negligible fixed-grid seam and zero-tilt strip errors. -/
import FH.V22_Local
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}

variable {γ α δ L : ℝ}

theorem little (h : α < δ) (l : 0 < L) (e : 0 < ε) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * (L*t)^α ≤ t^δ * ε := by
  have z := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul (C*L^α)
  rw [mul_zero] at z
  filter_upwards [eventually_gt_atTop 0,z.eventually (gt_mem_nhds e)] with t p a
  rw [Real.mul_rpow l.le p.le]
  have e' : (C*L^α)*t^(-(δ-α)) < ε := a
  calc
    _ = t^δ*((C*L^α)*t^(-(δ-α))) := by
      rw [mul_left_comm (t^δ),(Real.rpow_add p δ (-(δ-α))).symm, show δ + -(δ-α) = α by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e'.le (by positivity)

theorem small_error (a : FH.U.Sq rk Y cs) (h : α < -Y.P₀.γ + -Y.P₀.γ)
    (e : 0 < ε) (C : ℝ) (j : ℕ) : ∀ᶠ n in atTop,
    C * (3*dyadic (cs n) j/4)^α ≤ (primary (cs n))^2 * ε := by
  let L := (3:ℝ)/2^j/4
  have l : 0 < L := by unfold L;positivity
  filter_upwards [a.top.eventually (little h l e C),a.top.eventually (eventually_gt_atTop 0)]
    with n w hn
  rw [primary,(a.pri n).same.2.1,sq,←Real.rpow_add hn,dyadic,
    show 3*((cs n).D / 2^j)/4 = L*(cs n).D by unfold L;ring]
  exact w

theorem vanishing_toll (hy : FixOk Y) (a : FH.U.Sq rk Y cs) (e : 0 < ε) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ Q : Box,
      toll (cs n).P * (Q.vol/(3*dyadic (cs n) j/4)) ≤ (primary (cs n))^2 * Q.vol * ε := by
  have m := small_error a (show (-1:ℝ) < -Y.P₀.γ + -Y.P₀.γ by linarith [hy.g2]) e
    (toll Y.P₀) j
  filter_upwards [m] with n hn Q
  have t : toll (cs n).P = toll Y.P₀ := by
    unfold toll packC
    rw [(a.pri n).same.1,(a.pri n).same.2.2.2.2.2.2.2.2.2]
  rw [t,div_eq_mul_inv Q.vol]
  rw [Real.rpow_neg_one] at hn
  linarith only [mul_le_mul_of_nonneg_left hn (volume_nn Q)]

#print axioms small_error
#print axioms vanishing_toll
end FH.V22
