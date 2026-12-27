/-
FH.Fp21_Centre. Central candidates at full width.
-/
import FH.Fp21_Seat
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
def midCand (Q : Box) (d : ℝ) : RCand := ⟨(Q.x1 + Q.L1 / 2, Q.x2 + Q.L2 / 2, Q.t0 + Q.len / 2), (1 - 8 * d) * Q.s, fun ph => if ph = Q.ph then 1 else 0, d⟩
theorem centre {P : Params} {Q : Box} {d : ℝ} (hQ : Q.IsCube) (hd : 0 < d) (hd2 : d ≤ 1 / 20) (hK : 256 ≤ P.K) (hD : 2048 / d ≤ Q.s) :
    (midCand Q d).Ok P Q.s (5/2*d) d Q := by
  classical
  have hD' : 2048 ≤ d * Q.s := by rwa [div_le_iff₀ hd, mul_comm] at hD
  have hs : 0 < Q.s := lt_of_lt_of_le (by positivity) hD
  have hu : 0 < (1 - 8 * d) * Q.s := mul_pos (by linarith) hs
  have hK' : (256 : ℝ) ≤ P.K := by exact_mod_cast hK
  refine ⟨?_, ?_, ?_, le_rfl, by change d ≤ 1 / 8; linarith, ?_⟩
  · change Q.s / (2 * P.K ^ 2) ≤ (1 - 8 * d) * Q.s
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (1 - 8 * d) * (2 * (P.K : ℝ) ^ 2) := by nlinarith
    nlinarith
  · change (1 - 8 * d) * Q.s ≤ Q.s; nlinarith
  · simp [midCand]
  · intro ph v _ hv y hy
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hv
    simp only [midCand] at a1 a2 a3 a4 a5 a6
    have hdu : d * ((1 - 8 * d) * Q.s) ≤ d * Q.s := by gcongr; nlinarith
    have hL := abs_le.1 (Lof_near hu.le)
    have hq := abs_le.1 hQ.2.2.1; norm_num [b₀] at hq
    have hq2 : (Q.L2 : ℝ) = Q.L1 := by rw [hQ.2.1]
    have hlen := hQ.2.2.2
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hy
    simp only [midCand, cand, Box.t1, if_pos hu] at b1 b2 b3 b4 b5 b6
    have r1 := abs_le.1 (rndR_near ph.o.1 ph.up1 (Q.x1 + Q.L1 / 2 + 1 / 2 + v.1 - Lof ((1 - 8 * d) * Q.s) / 2))
    have r2 := abs_le.1 (rndR_near ph.o.2 ph.up2 (Q.x2 + Q.L2 / 2 + 1 / 2 + v.2.1 - Lof ((1 - 8 * d) * Q.s) / 2))
    intro z hz
    obtain ⟨c1, c2, c3⟩ := hz
    rw [abs_le] at c1 c2 c3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (unfold Box.t1; linarith) | linarith
#print axioms centre
end FH.Fp21
