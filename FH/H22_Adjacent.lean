import FH.H22_Slope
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

variable {f : Vec → ℝ}

theorem distance_site (h : panel Q j) (h₁ : |y.1-x.1| ≤ 1) (h₂ : |y.2-x.2| ≤ 1)
    (t : ℝ) : dist (position Q x t) (position Q y t) ≤ 1/2^j := by
  obtain ⟨hp,hs,_⟩ := wide h
  have hu : (1:ℝ) / Q.L1 ≤ 1/2^j := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [band h,show (0:ℝ)<2^j by positivity]
  have h₃ : |(x.1:ℝ)-y.1| ≤ 1 := by rw [abs_sub_comm];exact_mod_cast h₁
  have h₄ : |(x.2:ℝ)-y.2| ≤ 1 := by rw [abs_sub_comm];exact_mod_cast h₂
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun o => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply]
  fin_cases o
  · change |((x.1:ℝ)-x0 Q)/Q.L1-((y.1:ℝ)-x0 Q)/Q.L1| ≤ _
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right h₃ hp.le).trans hu
  · change |((x.2:ℝ)-y0 Q)/Q.L2-((y.2:ℝ)-y0 Q)/Q.L2| ≤ _
    rw [←(V22.Fits.cube h).2.1,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right h₄ hp.le).trans hu
  · simp [position]

theorem slope_error (h : panel Q j) : |Q.s/(Q.L1:ℝ)-1| ≤ 1/2^j := by
  obtain ⟨hp,hs,hu⟩ := wide h
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
  refine (div_le_div_of_nonneg_right hu hp.le).trans ?_
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith [band h,show (0:ℝ)<2^j by positivity]

#print axioms distance_site
#print axioms slope_error
end FH.H22
