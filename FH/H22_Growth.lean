import FH.H22_SumWall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def meshCost (σ : ℝ) (m : ℕ) := 2*(128*(1/(σ*Real.log 2)) + 9 + 4*(m:ℝ))

theorem mesh_pos (h : 0 < σ) (m : ℕ) : 0 < meshCost σ m := by
  have u := Real.log_pos (show (1:ℝ)<2 by norm_num)
  unfold meshCost
  positivity

theorem gap_growth (h : 0 < σ) (hm : 0 < m) (d : (m:ℝ) ≤ D) :
    gap D (lastLevel m D) ≤ meshCost σ m * D^σ := by
  have t : (1:ℝ) ≤ m := by exact_mod_cast hm
  have v := t.trans d
  have hw := FH.Fin.lastLevel_spec _ _ hm d
  have hd := zero_lt_one.trans_le v
  have u := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have n : (2:ℝ)^lastLevel m D ≤ D := by
    have r := (le_div_iff₀ (by positivity)).mp hw.1
    exact (le_mul_of_one_le_left (by positivity) t).trans r
  have a := Real.log_le_log (by positivity) n
  rw [Real.log_pow] at a
  have b : (lastLevel m D : ℝ) ≤ (1/(σ*Real.log 2))*D^σ := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have q := (le_div_iff₀ h).mp (a.trans (Real.log_le_rpow_div hd.le h))
    exact (by convert q using 1;ring)
  have w := Real.one_le_rpow v h.le
  unfold gap meshCost
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg m : (0:ℝ) ≤ m),hw.2]

#print axioms gap_growth
end FH.H22
