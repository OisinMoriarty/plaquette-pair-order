/-
FH.Fp21_Iterate. Contraction induction at all fixed fractions, then removal of the coarse coefficient.
-/
import FH.Fp21_Border
import FH.Fp21_Inner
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

theorem combine (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (g : FH.U.GAt (XF X Cs ps) cs q) (z : Fin 3 → ℝ) (hq : 0 ≤ q z) (he : 0 < η)
    (hm : 0 ≤ m) (ih : Iter rk (XF X Cs ps) cs z (q z+η+m)) :
    Iter rk (XF X Cs ps) cs z (q z+η+m*speed) := by
  intro a sm ss f
  have ht := toll_late d.good h.old (half_pos sm.1) (spare_pos he) (8*debit X.X.P₀)
  filter_upwards [prepare d h sm f, ht, f.bounds h.old.top sm.1,
    border d h sm f (by positivity) (spare_pos he) ih,inner h.old g sm f he]
    with n p h₁ h₂ h₃ h₄
  exact improve d.tools p.res p.setup p.arr p.wide p.fee p.high hq (sq_nonneg _) he.le hm
    (h₁ _ h₂.1) h₃ h₄

theorem iterate (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (g : FH.U.GAt (XF X Cs ps) cs q) (z : Fin 3 → ℝ) (hq : 0 ≤ q z) (he : 0 < η)
    (j : ℕ) :
    Iter rk (XF X Cs ps) cs z (q z+η+reserveM X Cb z*speed^j) := by
  induction j with
  | zero => exact fun _ sm _ f => base d h sm f hq he
  | succ j ih =>
    rw [pow_succ, ←mul_assoc]
    exact combine d h g z hq he (mul_nonneg (M_pos d.ok Cb z).le (pow_nonneg speed_pos.le _)) ih

theorem sharp (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (g : FH.U.GAt (XF X Cs ps) cs q) (z : Fin 3 → ℝ) (hq : 0 ≤ q z) (he : 0 < ε) :
    Iter rk (XF X Cs ps) cs z (q z+ε) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one speed_pos.le speed_lt).const_mul (reserveM X Cb z)
  rw [mul_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  intro a sm ss f
  filter_upwards [iterate d h g z hq (half_pos he) j a sm ss f] with n b Q hc hs G
  exact (b Q hc hs G).mono (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) (volume_nn _))

#print axioms sharp
end FH.Fp21
