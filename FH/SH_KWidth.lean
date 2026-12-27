/-
  All residual widths use a single price window. The two volume coefficients also control empty insertions.
-/
import FH.SH_KMarket
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.MF FH.QG.SH.MF.Tr
variable {α ε A M R r σ : ℝ} {ι : Type} {S : Finset Pos}
structure Width (w n σ : ℝ) : Prop where
  min : (mesh 0:ℝ) ≤ w
  nn : 0 ≤ w
  fit : w ≤ 256*n
  charge : w^σ ≤ 256*n^σ
  cost : w^(-1+σ) ≤ 8*n^(σ-1)

theorem width (hd : 256 ≤ d) (hn : 1 ≤ s) (hu : s ≤ 8*d) (hs : 0 < σ) (hh : σ ≤ 1) :
    ∃ w, w ≤ d ∧ Width w s σ := by
  let w := min d (max 256 s)
  have hl : 256 ≤ w := le_min hd (le_max_left _ _)
  have hw : 0 < w := by linarith
  have hf : w ≤ 256 * s := (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  have h8 : s ≤ 8 * w := by
    have h₁ : s / 8 ≤ w := le_min (by linarith) (le_trans (by linarith : s/8 ≤ s) (le_max_right _ _))
    linarith
  refine ⟨w,min_le_left _ _,by norm_num [mesh,b₀];exact hl,hw.le,hf,?_,?_⟩
  · refine (Real.rpow_le_rpow hw.le hf hs.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hh) (by positivity)
  · rw [show -1+σ = σ-1 by ring]
    have h1 := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hn) h8 (sub_nonpos.mpr hh)
    rw [Real.mul_rpow (by norm_num) hw.le] at h1
    have h2 : (8:ℝ)^(-1:ℝ) ≤ (8:ℝ)^(σ-1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h2
    linarith only [h1,mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hw.le (σ-1))]


def fixedA (α : ℝ) := 1+8*α
def fixedB (B : ℝ) := 4096+64*B
theorem fixedA_le (ha : 0 < α) : 1 ≤ fixedA α := le_add_of_nonneg_right (by positivity)
theorem fixedB_le (hb : 0 < B) : 4096 ≤ fixedB B := le_add_of_nonneg_right (by positivity)

namespace Market
variable (h : Market rk c w β γ α B C)
include h

theorem surface : c.D^(2+c.P.σ) ≤ w.A c γ := by
  have hd : 0 < c.D := by linarith [h.large]
  have hg := h.gauge
  unfold Wit.A
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) hg

theorem one : 1 ≤ w.A c γ :=
  le_trans (Real.one_le_rpow (by linarith [h.large]) (by linarith [h.sigma])) h.surface

theorem base : 1 ≤ fixedA α * w.A c γ :=
  one_le_mul_of_one_le_of_one_le (fixedA_le h.quad) h.one

theorem upperA : 8*α*(n3 w.b ^ 2*c.D^3) + w.B + γ ≤ fixedA α * w.A c γ := by
  have hd : 0 < c.D := by linarith [h.large]
  have hp := h.quad
  have hg := h.gauge
  have hf : n3 w.b ^ 2*c.D^3 ≤ w.A c γ := by
    unfold Wit.A
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (le_max_right _ _)) (by positivity)) hg
  have he : w.B + γ ≤ w.A c γ := by
    unfold Wit.A
    exact add_le_add_right (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) (by positivity)) _
  unfold fixedA
  linarith only [he,mul_le_mul_of_nonneg_left hf (show 0 ≤ 8*α by positivity)]

theorem reduce (t : Boxes ι) (he : t.b = w.b) (hu : Width u s c.P.σ) :
    t.price c.P α B C u w.Q - c.P.p*w.Q.vol + w.B + γ ≤
      Patch.rate (fixedA α * w.A c γ) (fixedB B * c.D^3) c.P.σ s +
      α*t.bulk + (256*C*s^c.P.σ)*t.area u := by
  have ha := h.quad
  have hb := h.skin
  have hc := h.area
  have hd : 0 < c.D := by linarith [h.large]
  have h₁ := mul_le_mul_of_nonneg_left h.volume (show 0 ≤ α * n3 w.b^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul h.volume hu.cost (Real.rpow_nonneg hu.nn _) (by positivity)) hb.le
  have h₃ := mul_le_mul_of_nonneg_left hu.charge (mul_nonneg hc.le (t.area_nn u))
  have h₄ : 0 ≤ s := by linarith [hu.nn,hu.fit]
  have h₅ : 0 ≤ c.D^3 * s^(c.P.σ-1) := by positivity
  unfold Boxes.price Patch.rate fixedB
  rw [he]
  linarith only [h₁,h₂,h₃,h₅,h.upperA]

end Market

#print axioms Market.reduce
#print axioms Market.base
end FH.QG.SH.Gauge
