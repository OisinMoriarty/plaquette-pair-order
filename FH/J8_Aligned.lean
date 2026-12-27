/- Tiling an aligned rectangle by congruent, translated, exact cubes. -/
import FH.J8_Frame
import FH.R8_PBase
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.R8 FH.R8.Q
variable {Q B : Box} {M L D : ℝ} {u w : ℕ} {n : ℕ × ℕ × ℕ}

variable {S : State} {Φ : MPot} {str cμ p A : ℝ} {b : V3_D}

theorem tile (h : Align B (b₀*w) n) (hw : 1 ≤ w)
    (f : Fixed S str cμ Φ) (hp : PotOk S.P S.Φ) (hb : n3 b ≤ 1)
    (d1 : (B.L1 : ℝ) ≤ M) (d2 : (B.L2 : ℝ) ≤ M) (d3 : B.len ≤ M)
    (H : openSup S str (cubeBox w) b ≤
      ((p * (cubeBox w).vol + A * (cubeBox w).vol : ℝ) : EReal)) :
    openSup S str B b ≤ (((16 + 2112 * S.P.τ) * ((n.1 + n.2.1 + n.2.2) * M ^ 2) +
      p * B.vol + A * B.vol : ℝ) : EReal) := by
  let a : ℕ → ℕ := fun _ => b₀*w
  let t : ℕ → ℝ := fun i => a i
  have pos : 1 ≤ b₀*w := Nat.mul_pos (by norm_num [b₀]) hw
  have hd : FHGR.Div B.L1 B.L2 B.len n a a t := by
    refine ⟨h.pos, by simp [a,h.d1], by simp [a,h.d2], by simp [t,a,h.d3],
      fun _ _ => pos, fun _ _ => pos, fun _ _ => by unfold t a; exact_mod_cast pos⟩
  have key := KQ.div_up f.sup f.mu f.nu hb f.strip (c := n) hd ⟨le_rfl,le_rfl,le_rfl⟩
    d1 d2 d3 (p := p) (A := A) fun i hi => by
      obtain ⟨c1,c2,c3⟩ := FHGR.gbox_cube (Q := B) hd (dvd_mul_right b₀ w) hi rfl rfl rfl
      obtain ⟨r,s,j,hr,hs,hj⟩ := h.corner
      have G : KQ.GCube w (FHGR.gbox B a a t i) := by
        refine ⟨c1, by rw [c2]; push_cast; rfl, by rw [c3]; push_cast; rfl,
          r + i.1*w, s + i.2.1*w, j + i.2.2*w, ?_, ?_, ?_⟩
        · simp [FHGR.gbox,a,hr]; ring
        · simp [FHGR.gbox,a,hs]; ring
        · simp [FHGR.gbox,a,t,hj]; ring
      refine KQ.cube_tr hp hw G ?_
      rwa [KQ.gc_vol G, ← KQ.cb_vol hw]
  have eq : B.vol = (∑ i ∈ Finset.range n.1, (a i : ℝ)) *
      (∑ i ∈ Finset.range n.2.1, (a i : ℝ)) * ∑ i ∈ Finset.range n.2.2, t i := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hd.s1, hd.s2, hd.s3]
    rfl
  simpa only [← eq,sub_self,mul_zero,add_zero] using key

end FH.J8
#print axioms FH.J8.tile
