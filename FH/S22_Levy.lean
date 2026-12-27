import FH.S22_Clip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}

theorem unit_pos (h : 0 < c.D) : 0 < unit c := mul_pos (amp_pos _ _ h) (pow_pos h _)

theorem levy_bound (h : 0 < c.D) (e : 0 < u) (j : ℕ) (v : ℝ) :
    levy c u j v ≤ er (fee c u (2^j) * (v/unit c)^2) := by
  have t := unit_pos h
  have g := amp_pos c.P c.H e
  unfold levy
  have a : 0 < TT c.P c.H u := by unfold TT; positivity
  rw [←ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (by positivity)) (by positivity)).trans_eq ?_
  unfold fee
  rw [div_pow (|v|),sq_abs]
  field_simp

theorem cap_bound (h : 0 < c.D) (e : 0 < u) (j : ℕ) {v m : ℝ}
    (t : |v| ≤ |m| + τ*unit c) : 2*levy c u j v ≤ er (cap c u τ j m) := by
  have y := unit_pos h
  have f := fee_pos h e (by positivity : (0:ℝ) < 2^j)
  have g : |v/unit c| ≤ |m/unit c| + τ := by
    rw [abs_div,abs_div,abs_of_pos y,div_le_iff₀ y,add_mul,div_mul_cancel₀ _ y.ne']
    exact t
  have r : (v/unit c)^2 ≤ 2*((m/unit c)^2+τ^2) := by
    have s := pow_le_pow_left₀ (abs_nonneg _) g 2
    nlinarith [sq_nonneg (|m/unit c|-τ),sq_abs (v/unit c),sq_abs (m/unit c)]
  refine (mul_le_mul_left' (levy_bound h e j v) 2).trans ?_
  rw [show (2:ℝ≥0∞) = er 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left r f.le]

#print axioms cap_bound
end FH.S22
