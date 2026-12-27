/-
FH.R8_QSeq. Pointwise estimates along a G sequence with a prescribed QLim.
-/
import FH.R8_QState
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U
open FHG (Model Fix3)
open FH.T (caseOf)

def values (c : DConst) (m : ℕ → FHGR.Mem) (S : ℕ → State) (j n : ℕ) (z : V3_D) : ℝ :=
  val (S n) c.str (m n).R j z

structure Seq (M : Model) (F : Fix3) (Cp : ℝ) (c : DConst) (m : ℕ → FHGR.Mem)
    (S : ℕ → State) (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ) : Prop where
  h0 : 0 ≤ c.str
  h16 : c.str ≤ 16
  pos : 0 ≤ c.cμ
  top : Tendsto (fun n => (m n).R) atTop atTop
  pt : ∀ n, Point M F Cp c (m n) (S n)
  lim : FHGR.QLim M F m g q

variable {M : Model} {F : Fix3} {Cp : ℝ} {c : DConst} {m : ℕ → FHGR.Mem}
    {S : ℕ → State} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}
variable (h : Seq M F Cp c m S g q)
include h

lemma Seq.side_est (j : ℕ) (z : V3_D) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 ≤ dIdx (m n).R j ∧ side (m n).R j ≤ (m n).R ∧
      K * (side (m n).R j) ^ 2 ≤ ε * (((m n).a F) ^ 2 * (side (m n).R j) ^ 3) ∧
      n3 (aR (S n).P (m n).R • z) ≤ 1 := by
  have hg : 0 < F.X.P₀.γ ∧ F.X.P₀.γ < 1/2 := by
    rw [← (h.pt 0).ok.same.γ]
    have e := (h.pt 0).ok.exp
    exact ⟨e.θpos.trans e.θγ, e.γhalf⟩
  filter_upwards [h.top.eventually (side_ev (K := K) hg.2 he j z hg.1)] with n hn
  rw [(h.pt n).amp]
  exact hn.2

lemma Seq.tilt (z : V3_D) : ∀ᶠ n in atTop, n3 (aR (S n).P (m n).R • z) ≤ 1 :=
  (h.side_est 1 z 0 one_pos).mono fun _ p => p.2.2.2

lemma Seq.cvx (hz : FHGR.U.X.HolZ M) (j : ℕ) : ECvx (values c m S j) := by
  intro x y α β a b hab
  filter_upwards [h.tilt x, h.tilt y, h.tilt (fun i => α * x i + β * y i)] with n hx hy hw
  exact (h.pt n).cvx hz h.h0 j x y α β a b hab hx hy hw

lemma Seq.upper : Upper (values c m S) g := by
  intro j hj z ε hε
  have L := h.lim.1 j hj z
  have E : (g j z : EReal) < ((g j z + ε/2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
  filter_upwards [L.eventually (gt_mem_nhds E), h.side_est j z |Cp| (half_pos hε)] with n hn b
  obtain ⟨i,s,e,w⟩ := b
  have a := (h.pt n).upper h.h0 h.h16 i s w e hn.le
  exact a.trans (by linarith)

lemma Seq.no_parent {j : ℕ} (hj : 1 ≤ j) (z : V3_D) {U : ℝ} (hU : U < g j z) (K : ℝ) :
    ∀ᶠ n in atTop, ¬∀ Q : Box, Q.IsCube → Q.s = side (m n).R j → (Q.L1 : ℝ) = side (m n).R j →
      openSup (S n) 16 Q (aR (S n).P (m n).R • z) ≤
      ((((S n).P.p + aR (S n).P (m n).R ^ 2 * U) * Q.vol + K * (side (m n).R j) ^ 2 : ℝ) : EReal) := by
  let ε := (g j z - U) / 2
  have he : 0 < ε := half_pos (sub_pos.2 hU)
  have hl : ((U + ε : ℝ) : EReal) < g j z := EReal.coe_lt_coe_iff.2 (by unfold ε; linarith)
  filter_upwards [(h.lim.1 j hj z).eventually (lt_mem_nhds hl), h.side_est j z (K + |Cp|) he]
    with n hn hh
  obtain ⟨i,s,e,_⟩ := hh
  exact fun w => not_le_of_gt hn ((h.pt n).parent (z := z) i s e w)

/-- No pressure identification for the arbitrary sequences in SameQ is
    assumed. The upper half of the limit at one ratio and tilt zero suffices. -/
lemma Seq.pressure_le : ∀ᶠ n in atTop, pressure (S n) c.str ≤
    (S n).P.p + (|g 1 0| + 2) * (aR (S n).P (m n).R)^2 := by
  filter_upwards [h.upper 1 le_rfl 0 1 one_pos,
    h.side_est 1 0 (6 * (16 + 2112 * F.X.P₀.τ)) one_pos] with n hu hh
  obtain ⟨i, -, he, hw⟩ := hh
  have f := (h.pt n).fixed h.h0
  let D := (m n).R
  let w := dIdx D 1
  let a := aR (S n).P D
  let s := side D 1
  have ws : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w from i)
  have b0 : 0 < (b₀ : ℝ) := by norm_num [b₀]
  have p : 0 < s := by change 0 < (b₀ : ℝ) * w; positivity
  have hs : seam (S n) / w ≤ a^2 := by
    rw [← (h.pt n).amp, ← (h.pt n).ok.same.τ, one_mul] at he
    change 6 * (16 + 2112 * (S n).P.τ) * s ^ 2 ≤ a ^ 2 * s ^ 3 at he
    rw [seam, div_div, div_le_iff₀ (mul_pos b0 ws)]
    change _ ≤ a^2 * s
    exact le_of_mul_le_mul_right (show _ * s ^ 2 ≤ _ * s ^ 2 by linarith only [he]) (by positivity)
  have hv : (cubeBox w).vol = s ^ 3 := (exact_origin i).2.2.2
  have ht := (val_le_iff f (zero_lt_one.trans_le (h.pt n).hd) (z := 0) hw 1).1 hu
  rw [smul_zero, Qj, ← f.rate_eq, EReal.coe_le_coe_iff] at ht
  have hr : rate (S n) c.str w ≤ (S n).P.p + a ^ 2 * (g 1 0 + 1) := by
    apply le_of_mul_le_mul_right _ (cube_pos w)
    change rate (S n) c.str w * (cubeBox w).vol ≤ (S n).P.p * (cubeBox w).vol +
      a ^ 2 * (cubeBox w).vol * (g 1 0 + 1) at ht
    linarith only [ht]
  refine (f.press_le i).trans ?_
  change rate (S n) c.str w + seam (S n) / w ≤ (S n).P.p + (|g 1 0| + 2) * a ^ 2
  linarith only [hs, hr, mul_le_mul_of_nonneg_right (le_abs_self (g 1 0)) (sq_nonneg a)]

end FH.R8.Q
#print axioms FH.R8.Q.Seq.pressure_le
#print axioms FH.R8.Q.Seq.no_parent
