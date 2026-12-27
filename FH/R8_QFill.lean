/-
FH.R8_QFill. Cover the central cube by translated copies of the aligned
test cube, paying the explicit cut cost. Combine with the exterior pieces.
-/
import FH.R8_QGeom
import FH.R8_QCut
import FH.R8_QRect
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.DR
variable {S : State} {Φ : MPot} {cμ str M D a B U : ℝ}
    {N w k j : ℕ} {Q : Box} {b : V3_D}

def charge (P : Params) (k : ℕ) : ℝ := (16 + 2112 * P.τ) * (3 * ((k : ℝ) + 1))

def edge (P : Params) (N : ℕ) : ℝ := 9 * (16 + 2112 * P.τ) + charge P (N-2)

lemma center_price (f : Fixed S str cμ Φ) (hP : PotOk S.P S.Φ) (hb : n3 b ≤ 1)
    (hk : 1 ≤ k) (hw : 1 ≤ w) (hq : KQ.GCube (k*w) Q)
    (test : openSup S str (cubeBox w) b ≤
      ((S.P.p * (cubeBox w).vol + a^2 * (cubeBox w).vol * U : ℝ) : EReal)) (B : ℝ) :
    openSup S str Q b ≤ (((S.P.p + a^2 * B) * Q.vol +
      (a^2 * (U-B) * ((b₀ : ℝ) * (k*w:ℕ))^3 +
       charge S.P k * ((b₀ : ℝ) * (k*w:ℕ))^2) : ℝ) : EReal) := by
  rw [KQ.cb_vol hw] at test
  refine KQ.cube_tr hP (Nat.mul_pos hk hw) hq ?_
  refine (KQ.cube_div f.sup f.mu f.nu hb f.strip (r := 0) (p := S.P.p) (A := a^2 * U)
    (by rfl) hk hw ?_).trans (le_of_eq ?_)
  · intro B' hB'
    apply KQ.cube_tr hP hw hB'
    exact test.trans_eq (by congr 1; ring)
  · rw [KQ.gc_vol hq]
    congr 1
    unfold charge
    push_cast
    ring

lemma frame_price (f : Fixed S str cμ Φ) (hP : PotOk S.P S.Φ) (hb : n3 b ≤ 1)
    (hQ : Q.IsCube) (eQ : Q.s = M) (eq : (Q.L1 : ℝ) = M)
    (hw : 512 ≤ (b₀ : ℝ) * w) (hn : 3 ≤ N)
    (lo : N * ((b₀ : ℝ) * w) ≤ M) (hi : M ≤ (N + 1) * ((b₀ : ℝ) * w))
    (test : openSup S str (cubeBox w) b ≤
      ((S.P.p * (cubeBox w).vol + a^2 * (cubeBox w).vol * U : ℝ) : EReal))
    (hB : 0 ≤ B) (prices : ∀ Q : Box, F8.Large Q (((b₀ : ℝ) * w) / 2) →
      openSup S 16 Q b ≤ (((S.P.p + a^2 * B) * Q.vol : ℝ) : EReal)) :
    openSup S 16 Q b ≤ (((S.P.p + a^2 * (U + (B + |U|) * (9 / N))) * Q.vol +
      edge S.P N * M^2 : ℝ) : EReal) := by
  have hw' : 512 ≤ b₀ * w := by exact_mod_cast hw
  have lo' : N * (b₀ * w) ≤ Q.L1 := by exact_mod_cast lo.trans_eq eq.symm
  obtain ⟨w1, k1, hl, hf⟩ := frame_dims hw' hn lo'
  have d2 : (Q.L2 : ℝ) = M := by rw [← hQ.2.1, eq]
  have d3 : Q.len = M := hQ.2.2.2.trans eQ
  obtain ⟨a1, a2, a3, hd, large, cube, inner⟩ := mk_frame hQ.2.1 (d3.trans eq.symm) hw' hl hf
  have center := center_price f hP hb k1 w1 cube test B
  have outer := fun i hi => prices _ (by rw [← Nat.cast_mul]; exact large i hi)
  refine (mixed_frame f.sup hb hd inner eq.le d2.le d3.le f.strip outer center).trans
    (EReal.coe_le_coe_iff.2 ?_)
  have vol : Q.vol = M^3 := by unfold Box.vol; rw [eq, d2, d3]; ring
  rw [vol]
  have e : (b₀ : ℝ) * (((N-2)*w : ℕ) : ℝ) = ((N:ℝ)-2)*((b₀:ℝ)*w) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 2 ≤ N by omega)]
    push_cast
    ring
  exact frame_cost (C := charge S.P (N-2)) (by have := S.P.hτ; unfold charge; positivity)
    hB (by positivity) (by positivity) (by positivity) e lo hi

open FHG (Model Fix3)
variable {M₀ : Model} {F : Fix3} {Cp : ℝ} {c : DConst} {m : ℕ → FHGR.Mem}
    {U₀ : ℕ → State} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {A : PriorPreds}

theorem Seq.barrier [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h : Seq M₀ F Cp c m U₀ g q) (hF : F.Ok)
    (pri : ∀ n, SPrior_D A c (U₀ n) (m n).R)
    (p4 : KQ.P4 A F.X.P₀ c (fun _ _ => True) C₁ C₂) : Barrier (values c m U₀) g := by
  intro j hj z
  obtain ⟨B, hB, price⟩ := h.rect hF pri p4 z
  refine ⟨B, hB, fun k hk U hU => ?_⟩
  let N : ℕ := 2^k
  have hn : 3 ≤ N := (by norm_num : (3 : ℕ) ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hk)
  filter_upwards [h.no_parent hj z hU (edge F.X.P₀ N), h.tilt z, price (j+k),
    h.top.eventually (side_pair j k)] with n np hb pr hd
  by_contra! he
  have t := h.pt n
  have f := t.fixed h.h0
  obtain ⟨hw, lo, hi⟩ := hd
  have test := (val_le_iff f (zero_lt_one.trans_le t.hd) (z := z) hb (j+k)).1 he
  have e : (N : ℝ) = 2 ^ k := by simp [N]
  rw [← e] at lo hi
  apply np
  intro Q hQ eQ eq
  have b := frame_price f t.ok.pot hb hQ eQ eq (w := dIdx (m n).R (j+k)) hw hn lo hi test hB pr
  have ee : edge (U₀ n).P N = edge F.X.P₀ N := by unfold edge charge; rw [t.ok.same.τ]
  rw [ee, e] at b
  exact b

end FH.R8.Q
#print axioms FH.R8.Q.Seq.barrier
