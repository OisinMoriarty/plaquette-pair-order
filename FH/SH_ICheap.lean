/-
  For free, zero and infinite price sequences the flags can be tested at their original price.
-/
import FH.SH_IGap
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

theorem current_price (hs : SameP X.X.P₀ c.P) (hr : Range c)
    (hw : B9 c.P c.D c.H c.Hact) :
    FH.F8.Price X c.D c.H c.Hact := by
  unfold Range at hr
  unfold B9 at hw
  rw [same_ξ hs,same_cstar hs] at hr
  rw [same_δ hs] at hw
  exact ⟨hr,hw⟩

theorem lowered_price (hx : X.Ok) (hs : SameP X.X.P₀ c.P) (hd : 2 ≤ c.D) (hr : Range c)
    (hw : B9 c.P c.D c.H c.Hact) :
    FH.F8.Price X (3/4*c.D) c.H (lowered c) := by
  refine ⟨((current_price hs hr hw).down hx (by linarith) (by linarith)).high,?_,?_⟩
  · unfold lowered
    rw [same_δ hs]
  · unfold lowered
    exact (mul_le_mul_right' (ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))) _).trans_eq
      (one_mul _)

theorem regular (hx : X.Ok) (hs : SameP X.X.P₀ c.P) (hd : 2 ≤ c.D) (hr : Range c)
    (hw : B9 c.P c.D c.H c.Hact) (h : FH.U.WitOk rk w c Cb) :
    Nonempty (Offer rk X c w (gap c * c.Hs) (surcharge c w)) := by
  have hp : 0 < c.P.δ := by rw [same_δ hs]; exact del hx
  exact simple h (mul_nonneg (gap_pos hd hp).le ENNReal.toReal_nonneg)
    (lowered_price hx hs hd hr hw) (gap_cost hd hp hw)

theorem cheap (hx : X.Ok) (h : FH.U.WSqv rk (XF X Cs ps) Df0 Cb CA q ℓ md cs ws gg)
    (hm : md ≠ .pos) (hd : 2 ≤ (cs n).D) :
    Nonempty (Offer rk X (cs n) (ws n) (eta (cs n) md q) (gg n)) := by
  have hs : SameP X.X.P₀ (cs n).P := (h.sq.old.pri n).same
  have hw := h.sq.old.rate n
  have hp : 0 < (cs n).P.δ := by rw [same_δ hs];exact del hx
  have he : surcharge (cs n) (ws n) = gg n := by
    have hg := h.gauge
    cases md with
    | pos => exact False.elim (hm rfl)
    | free => simp [surcharge,(hg n).1,(hg n).2]
    | zero => simp [surcharge,(hg.2 n).1,(hg.2 n).2.2]
    | top =>
      have ht := lower_top hd hp hw (hg n).2.1
      simp [admitted (hg n).1,(hg n).2.2,ht]
  rw [eta,if_neg hm,←he]
  exact regular hx hs hd (h.rng n) hw (h.ok n)

#print axioms cheap
end FH.QG.SH.Gauge
