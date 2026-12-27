/-
FH.F7_Large. The total lost premium at scale three quarters is at most four K times volume divided by side.
-/
import FH.F7_Pack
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

def level (P : Params) (s : ℝ) := 4*(P.K:ℝ)/s

theorem large_one (hs : 0 < s) (hk : 0 < P.K) (hf : 1 ≤ F.r)
    (h : ¬ fits P s F) (p : F.rho+d ≤ 2) :
    (F.rho+d)*F.r^(3/2:ℝ) ≤ level P s*F.r^3 := by
  have k : (0:ℝ) < P.K := by exact_mod_cast hk
  have z : 0 < F.r := by linarith
  have r2 : F.r^(3/2:ℝ) ≤ F.r^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have i : (3/4*s)/(P.K:ℝ) < F.r := not_le.mp (fun a => h (decide_eq_true a))
  have m := (div_lt_iff₀ k).mp i
  have a : 2 ≤ level P s * F.r := by
    rw [level,div_mul_eq_mul_div,le_div_iff₀ hs];linarith
  calc _ ≤ 2 * F.r^2 := mul_le_mul p r2 (by positivity) (by norm_num)
       _ ≤ (level P s * F.r)*F.r^2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
       _ = _ := by ring

theorem gain (hs : 0 < s) (hk : 0 < P.K) (hf : ∀ F ∈ Fl, 1 ≤ F.r)
    (p : ∀ F ∈ Fl, F.rho+d ≤ 2) :
    reward Fl + d*load Fl ≤ reward (fresh P s d Fl) + level P s * bulk Fl := by
  induction Fl with
  | nil => simp [fresh,bulk,load,reward]
  | cons F Fl ih =>
    have r := hf F (by simp)
    have a := ih (fun i h => hf i (by simp [h])) (fun i h => p i (by simp [h]))
    have t : 0 ≤ level P s * F.r^3 := by
      have : 0 ≤ F.r := by linarith
      unfold level;positivity
    by_cases i : fits P s F
    · rw [show fresh P s d (F::Fl) = raiseF d F :: fresh P s d Fl by simp [fresh,i]]
      simp only [load,reward,bulk,List.map_cons,List.sum_cons,raiseF] at a ⊢
      linarith only [a,t]
    · have q := large_one hs hk r i (p F (by simp))
      rw [show fresh P s d (F::Fl) = fresh P s d Fl by simp [fresh,i]]
      simp only [load,reward,bulk,List.map_cons,List.sum_cons] at a ⊢
      linarith only [a,q]

theorem raised (hs : 0 < s) (hk : 0 < P.K) (hf : FlagsOk P r₀ s Q Fl)
    (r1 : 1 ≤ r₀) (p : s^(-P.δ)+d ≤ 1) :
    reward Fl + d*load Fl ≤ reward (fresh P s d Fl) + level P s * Q.vol := by
  have a := gain hs hk (d:=d) (Fl:=Fl) (fun i h => r1.trans (hf.scale i h).1)
    (fun i h => by linarith [(hf.coef i h).2])
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bulk_le r1 hf)
    (by unfold level;positivity)))
#print axioms raised
end FH.F7
