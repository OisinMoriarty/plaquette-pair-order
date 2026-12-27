/- Two prices suffice. Fill the interior with translated copies of one
   exact cube. Apply only the coarser price on the thin residual frame. -/
import FH.J8_Aligned
import FH.J8_Shell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.R8 FH.R8.Q
variable {Q B : Box} {M L D : ℝ} {u w : ℕ} {n : ℕ × ℕ × ℕ}

variable {S : State} {Φ : MPot} {str cμ p A E N : ℝ} {b : V3_D}

theorem upper (hw : 1 ≤ w) (hu : 512 ≤ b₀*w)
    (f : Fixed S str cμ Φ) (hp : PotOk S.P S.Φ) (hb : n3 b ≤ 1)
    (sp : Span Q L M) (hl : 3*(↑(b₀*w) : ℝ) ≤ L) (hN : M ≤ N*↑(b₀*w))
    (he : 0 ≤ E) (outer : ∀ B : Box, F8.Large B (↑(b₀*w)/2) →
      openSup S 16 B b ≤ (((p + A + E) * B.vol : ℝ) : EReal))
    (H : openSup S str (cubeBox w) b ≤
      ((p * (cubeBox w).vol + A * (cubeBox w).vol : ℝ) : EReal)) :
    openSup S 16 Q b ≤ (((16 + 2112 * S.P.τ) * ((9 + 3 * N) * M ^ 2) +
      p * Q.vol + A * Q.vol + E * (9 * ↑(b₀*w) * M ^ 2) : ℝ) : EReal) := by
  let u := b₀*w
  have h0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < b₀*w by omega)
  obtain ⟨k1,h1⟩ := axis h0 (hl.trans sp.lo1)
  obtain ⟨k2,h2⟩ := axis h0 (hl.trans sp.lo2)
  obtain ⟨k3,h3⟩ := axis h0 (hl.trans sp.lo3)
  obtain ⟨a1,a2,a3,hd,lg,al,hi⟩ := frame (n := (k1,k2,k3)) (Q := Q) hu h1 h2 h3
  obtain ⟨d1,d2,d3,loss,count⟩ := align_bounds h0 hN sp h1 h2 h3 al
  let B := FHGR.gbox Q a1 a2 a3 mid
  let C := (16 + 2112 * S.P.τ) * (3 * N * M^2)
  have ht : openSup S str B b ≤
      (((p + A + E) * B.vol + (C - E * B.vol) : ℝ) : EReal) := by
    refine (tile al hw f hp hb d1 d2 d3 H).trans (EReal.coe_le_coe_iff.2 ?_)
    have hτ := S.P.hτ
    have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right count (sq_nonneg M))
        (show 0 ≤ 16 + 2112 * S.P.τ by positivity)
    change _ + p * B.vol + A * B.vol ≤ _
    unfold C
    linarith only [hk]
  have h := mixed_frame f.sup hb hd hi sp.hi1 sp.hi2 sp.hi3 f.strip
      (fun i j => outer _ (lg i j)) ht
  refine h.trans (EReal.coe_le_coe_iff.2 ?_)
  change Q.vol - B.vol ≤ 9 * ↑(b₀*w) * M ^ 2 at loss
  unfold C
  linarith only [mul_le_mul_of_nonneg_left loss he]

end FH.J8
#print axioms FH.J8.upper
