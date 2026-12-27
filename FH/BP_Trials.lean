/-
FH.BP_Trials. The fresh trial exponent dominates every fixed cubic cost, uniformly in the activity. The separation requirement implies that the largest trial side is at most the parent side.
-/
import FH.BP_Moment
import FH.R7_Hist
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {X : Fixd} {P : Params} {Q : Box} {e : Flag} {H : ℝ≥0∞}

def ratio (P : Params) : ℝ := 2 * (P.K:ℝ)^2

theorem ratio_same (s : SameP X.P₀ P) : ratio P = ratio X.P₀ := by
  unfold ratio;rw [s.2.2.2.2.2.2.2.2.2]

theorem ratio_pos (hX : FixOk X) : 0 < ratio X.P₀ := by
  have k : (0:ℝ) < X.P₀.K := by exact_mod_cast (show 0 < X.P₀.K by have := hX.kk.2.1;omega)
  unfold ratio;positivity

theorem side_le (hc : Q.IsCube) (rp : 0 < e.r)
    (h : Q.deep e.x (1.3*e.r+17)) : 2*e.r ≤ Q.s := by
  have h1 := (h (show (e.x.1,e.x.2.1,e.x.2.2-e.r) ∈ Q3 e.x (1.3*e.r+17) by
    simp only [Q3,abs_le]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)).2.2.2.2.1
  have h2 := (h (show (e.x.1,e.x.2.1,e.x.2.2+e.r) ∈ Q3 e.x (1.3*e.r+17) by
    simp only [Q3,abs_le]; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)).2.2.2.2.2
  unfold Box.t1 at h2
  linarith [hc.2.2.2]

theorem screen_up (hX : FixOk X) (s : SameP X.P₀ P) {r u : ℝ}
    (rp : 0 < r) (h : r ≤ u) (hr : Screened P H r) : Screened P H u :=
  hr.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow rp.le h (by rw [same_ξ s]; exact (ξ_pos hX).le)))

theorem TT2 (hX : FixOk X) (s : SameP X.P₀ P) (H : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    r^4 ≤ (⌈TT P H r ^ 2⌉₊:ℝ) := by
  have rr : 0 < r := by linarith
  obtain ⟨a,v⟩ := TT_mono_top P (by rw [s.2.2.2.2.2.1];exact hX.g12.1) H rr
  have k : r^2 ≤ TT P H r := by
    refine le_trans ?_ a
    rw [v,show r^2 = r^(2:ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by rw [s.2.1];linarith [hX.g2])
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show r^4 = (r^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) k 2

theorem half_pow (m : ℕ) : (1/2 : ℝ≥0∞) ^ m = E (-(m * Real.log 2)) := by
  have h2 : (1 / 2 : ℝ≥0∞) = er (1 / 2) := by
    have := er_frac 2 (by norm_num)
    push_cast at this
    exact this.symm
  unfold E
  rw [h2, ← ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [mul_comm, ← neg_mul, ← Real.log_inv, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  norm_num

theorem trial_ev (hX : FixOk X) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (P : Params) (H : ℝ≥0∞) (e : Flag), SameP X.P₀ P →
    D / ratio P ≤ e.r → ∀ (rk : RankRule) (h : MHist), 1/2 ≤ e.padm rk P H h →
    e.prob rk P H h ≤ E (-(C*D^3)) := by
  let k := ratio X.P₀
  have hk : 0 < k := ratio_pos hX
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop k,small_pow (show (3:ℝ)<4 by norm_num) C
      (show 0 < Real.log 2/k^4 by positivity)] with D hd ht P H e s hr rk h ha
  rw [ratio_same s] at hr
  have r : 1 ≤ D/k := (le_div_iff₀ hk).2 (by linarith)
  refine (prob_half P H e h ha).trans ?_
  rw [half_pow]
  apply E_le
  apply neg_le_neg
  norm_cast at ht
  refine ht.trans ?_
  rw [show Real.log 2/k^4*D^4 = (D/k)^4 * Real.log 2 by ring]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hr 4).trans (TT2 hX s H (r.trans hr))) h2.le

#print axioms side_le
#print axioms trial_ev
end FH.BP
