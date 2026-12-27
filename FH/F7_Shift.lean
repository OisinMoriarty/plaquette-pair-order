/-
FH.F7_Shift. Price shift on the three-quarter scale and the geometric overhead for F.7.
-/
import FH.F7_Compare
import FH.SH_IReady
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {c : Case} {w : Wit}
    {Cb B C β γ : ℝ}

def bonus (P : Params) := (3/4:ℝ)^(-P.δ)-1
def diff (P : Params) (s : ℝ) := bonus P * s^(-P.δ)

theorem bonus_pos (h : 0 < P.δ) : 0 < bonus P := by
  rw [bonus,sub_pos,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/4)]
  exact one_lt_inv₀ (by positivity) |>.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) h)

theorem diff_eq (P : Params) (hs : 0 < s) :
    s^(-P.δ) + diff P s = (3/4*s)^(-P.δ) := by
  rw [diff,bonus,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hs.le];ring

theorem diff_le (h : 0 < P.δ) (hs : 512 ≤ s) :
    s^(-P.δ) + diff P s ≤ 1 := by
  rw [diff_eq P (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

theorem flag_price (h : 0 < P.δ) (hs : 0 < s) (hf : FlagsOk P r₀ s Q Fl) :
    FlagsOk P r₀ (3/4*s) Q (fresh P s (diff P s) Fl) :=
  fresh_ok hf (mul_nonneg (bonus_pos h).le (by positivity)) (diff_eq P hs).le

theorem graph_price (hs : 0 < s) {Λ : ℝ}
    (e : ∀ i, Λ - s^(-P.δ) ≤ (G.edge i).charge) :
    ∀ i, Λ - (3/4*s)^(-P.δ) ≤ ((lowerG G (diff P s)).edge i).charge := by
  intro i
  change Λ - _ ≤ (G.edge i).charge - diff P s
  linarith [e i,diff_eq P hs]

theorem large_cube (hc : Q.IsCube) (hs : 512 ≤ Q.s) : Large Q (3/4 * Q.s) := by
  have a := (abs_le.mp hc.2.2.1).1
  norm_num [b₀] at a
  refine ⟨by linarith,?_,?_⟩
  · rw [← hc.2.1];linarith
  rw [hc.2.2.2];linarith

theorem cost_level (hs : 0 < s) (v : Q.vol ≤ 8*s^3) (P : Params) :
    level P s * Q.vol ≤ 32*(P.K:ℝ)*s^2 :=
  (mul_le_mul_of_nonneg_left v (show 0 ≤ level P s by unfold level;positivity)).trans_eq
    (by unfold level;field_simp;ring)

theorem cost_window (hs : 0 < s) (v : Q.vol ≤ 8*s^3) (σ : ℝ) :
    Q.vol*(3/4*s)^(-1+σ) ≤ (8*(3/4:ℝ)^(-1+σ))*s^(2+σ) := by
  refine (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (3/4*s)^(-1+σ))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) hs.le,
    show (2:ℝ)+σ=(↑(3:ℕ):ℝ)+(-1+σ) by push_cast;ring,Real.rpow_add hs (↑(3:ℕ)) (-1+σ),Real.rpow_natCast]
  ring
#print axioms flag_price
#print axioms cost_window
end FH.F7
