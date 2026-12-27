/-
FH.Fp21_Fee. The surface terms are negligible on each fixed fraction.
-/
import FH.Fp21_Sides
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
variable {α β σ x m y : ℝ} {ss uu : ℕ → ℝ}

theorem normalize {γ : ℝ} (hd : 0 < D) : D^(1 - 2*γ) = (D^(-γ))^2 * D := by
  rw [←Real.rpow_natCast (D^(-γ)) 2, ←Real.rpow_mul hd.le,←Real.rpow_add_one hd.ne']
  push_cast
  congr 1; ring

/-- Pay a fixed multiple of D^σ out of a scaled bulk price. The lower
fraction may be arbitrarily small but it is fixed before going to infinity. -/
theorem pay_late (h : FH.U.Sq rk Y cs) (hσ : σ < 1 - 2*Y.P₀.γ)
    (hb : 0 < β) (he : 0 < ε) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, β*(cs n).D ≤ u →
      L*(cs n).D^σ ≤ volumeRate (cs n)*ε*u := by
  filter_upwards [h.top.eventually (FH.small_pow hσ L (mul_pos he hb)),h.top.eventually_gt_atTop 0]
    with n k hd u hu
  rw [normalize hd] at k
  rw [volumeRate,(h.pri n).same.2.1]
  refine k.trans ?_
  have := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ((cs n).D^(-Y.P₀.γ))^2*ε by positivity)
  linarith only [this]

theorem toll_late (hy : FixOk Y) (h : FH.U.Sq rk Y cs)
    (hb : 0 < β) (he : 0 < ε) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, β*(cs n).D ≤ u → L ≤ volumeRate (cs n)*ε*u := by
  simpa only [Real.rpow_zero,mul_one] using pay_late h (by linarith [hy.g2] :
    (0:ℝ) < 1-2*Y.P₀.γ) hb he L

def reserveM (X : FHG.Fix3) (Cb : ℝ) (z : Fin 3 → ℝ) :=
  max X.X.C₁ Cb * n3 z^2 + 1

theorem M_pos (hx : X.Ok) (Cb : ℝ) (z : Fin 3 → ℝ) :
    0 < reserveM X Cb z := by
  have h : 0 < max X.X.C₁ Cb := hx.x.pos.2.2.2.1.trans_le (le_max_left _ _)
  unfold reserveM;positivity

theorem raw_price (h : FH.U.Sq rk (XF X Cs ps) cs)
    (hx : X.Ok) (hb : 0 < β) (Cb : ℝ) (z : Fin 3 → ℝ) :
    ∀ᶠ n in atTop, ∀ (w : ℝ), 0 < w → β*(cs n).D ≤ w → w ≤ (cs n).D →
    dem X (cs n).P Cb (V22.scale (cs n) z) w ≤
      (cs n).P.p + volumeRate (cs n)*reserveM X Cb z := by
  have hs : 0 < X.σ := hx.x.g11.1
  have lt : X.σ < 1 - 2*X.X.P₀.γ := by linarith [show 50*X.σ < 1-2*X.X.P₀.γ from hx.x.g11.2.1]
  let L := mainFee X.σ * (1+X.X.C₂)
  have hn : 0 ≤ L := mul_nonneg (fee_pos hs).le (by linarith [hx.x.pos.2.2.2.2.1])
  filter_upwards [pay_late h lt hb one_pos L] with n k w hw lo hi
  have hv : L * (w^X.σ / w) ≤ volumeRate (cs n) := by
    rw [←mul_div_assoc,div_le_iff₀ hw]
    have a := k w lo
    rw [mul_one] at a
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le hi hs.le) hn).trans a
  rw [dem,n3_scale (hw.le.trans hi),mul_pow,reserveM]
  unfold L volumeRate at *
  linarith only [hv]

#print axioms raw_price
end FH.Fp21
