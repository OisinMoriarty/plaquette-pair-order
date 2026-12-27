/- D.16(ii), constant field, arbitrary macroscopic rectangles.
   The bound holds even on enlarging the unrestricted strip to 16. -/
import FH.J8_Error
import FH.J8_Upper
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

variable {R : Run A P₀ c} {C₁ C₂ : ℝ}

def Rect (R : Run A P₀ c) (q : V3_D → ℝ) (str : ℝ) : Prop :=
  ∀ κ > 0, ∀ z : V3_D, ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q : Box,
    (∀ x ∈ [(Q.L1 : ℝ), (Q.L2 : ℝ), Q.len], κ * R.D n ≤ x ∧ x ≤ R.D n / κ) →
    openSup (R.S n) str Q (aR (R.S n).P (R.D n) • z) ≤
      (((R.S n).P.p * Q.vol + aR (R.S n).P (R.D n) ^ 2 * Q.vol * q z +
        ε * TR (R.S n).P (R.D n) : ℝ) : EReal)

theorem rect16 [FHGR.U.Item3] (h0 : 0 ≤ c.str) (pos : 0 ≤ c.cμ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hsup : ∀ᶠ n in atTop, ∃ Φ, KQ.Sup (R.S n) Φ) (lim : Density R g q) :
    Rect R q 16 := by
  intro κ hκ z ε hε
  obtain ⟨B,-,coarse⟩ := rect h0 pos p4 hsup lim z
  obtain ⟨j₀,hj⟩ := lim.1
  let C := |B - q z|
  let δ := ε/3 / (κ⁻¹ ^ 3)
  have hC : 0 ≤ C := abs_nonneg _
  have hδ : 0 < δ := by unfold δ; positivity
  have e1 : δ * κ⁻¹ ^ 3 ≤ ε/3 := by unfold δ; rw [div_mul_cancel₀ _ (by positivity)]
  have lt : q z < q z + δ/2 := by linarith
  obtain ⟨j,⟨hs,e2⟩,j0,hj'⟩ := ((choose_index hε hκ C).and
    ((eventually_ge_atTop j₀).and ((lim.2 z).eventually_le_const lt))).exists
  let N := κ⁻¹ * 2^(j+1)
  let K := (16 + 2112 * P₀.τ) * (9+3*N) * κ⁻¹^2
  filter_upwards [hsup, coarse j, hj j j0 z (δ/2) (half_pos hδ), side_est R j z 0 one_pos,
    R.top.eventually (FHGR.DN_low j), R.top.eventually ((side_top j).eventually_ge_atTop 512),
    seam_ev R K (show 0 < ε/3 by positivity)] with n supn cb lc se hl hu e3
  intro Q hQ
  obtain ⟨Φ,sup⟩ := supn
  obtain ⟨hw,-,-,hb⟩ := se
  have sp := span_iff.1 hQ
  have hD := zero_lt_one.trans_le (R.one n)
  have hi := FHGR.DN_le hD.le j
  rw [DN_eq] at hi hl
  obtain ⟨small,hN⟩ := room hκ hD hs hl hi
  let w := dIdx (R.D n) j
  let a := aR (R.S n).P (R.D n)
  have eq : (↑(b₀*w) : ℝ) = side (R.D n) j := by rw [Nat.cast_mul]; rfl
  have big : 512 ≤ b₀*w := by
    have h : (512:ℝ) ≤ ↑(b₀*w) := by rw [eq]; exact hu
    exact_mod_cast h
  have H : openSup (R.S n) c.str (cubeBox w) (a • z) ≤
      (((R.S n).P.p * (cubeBox w).vol + a^2 * (q z + δ) * (cubeBox w).vol : ℝ) : EReal) := by
    refine lc.2.trans (EReal.coe_le_coe_iff.2 ?_)
    change _ + a ^ 2 * (cubeBox w).vol * (g j z + δ/2) ≤ _
    rw [mul_right_comm (a^2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (F8.volume_nn _))
  have outer (V : Box) (lg : F8.Large V (↑(b₀*w)/2)) :
      openSup (R.S n) 16 V (a • z) ≤
        ((((R.S n).P.p + a^2 * (q z + δ) + a^2 * C) * V.vol : ℝ) : EReal) := by
    rw [eq] at lg
    refine (cb V lg).trans (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right ?_ (F8.volume_nn _)))
    change _ + a^2 * B ≤ _
    have e : B ≤ q z + δ + C := by unfold C; linarith [le_abs_self (B-q z)]
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg a)]
  have t := R.ok n
  refine (upper hw big (fixed t h0 sup) t.pot hb sp (by rw [eq]; exact small)
    (N := N) (by rw [eq]; exact hN) (mul_nonneg (sq_nonneg _) hC) outer H).trans
    (EReal.coe_le_coe_iff.2 ?_)
  rw [eq, t.same.τ]
  exact error_budget hκ hD hδ e1 hC e2 hi e3 (vol_up sp.hi1 sp.hi2 sp.hi3)

lemma Rect.mono {r s : ℝ} (h : Rect R q r) (hle : s ≤ r) : Rect R q s := by
  intro κ hk z ε he
  filter_upwards [h κ hk z ε he] with n hn
  intro Q hQ
  refine le_trans ?_ (hn Q hQ)
  unfold openSup
  refine iSup₂_le fun l hl => le_iSup₂_of_le l ?_ le_rfl
  intro a ha
  obtain ⟨x,t,t',f,b⟩ := hl a ha
  exact ⟨x,t,t',f,b.trans hle⟩

end FH.J8
#print axioms FH.J8.rect16
