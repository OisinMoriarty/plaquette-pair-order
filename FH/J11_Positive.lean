/- Uniform one-sided current concentration at every differentiability
   point, tested on one macroscopic interior rectangle. -/
import FH.J11_Scales
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FH.DR FH.J9 FH.J8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {R : Run A P₀ c}
    {z v x : V3_D} {t δ ε : ℝ}


lemma positive_moment (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (sup : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (r : J8.Rect R q 16) (lim : Density R g q) (hg : HasGrad q z v)
    (x : V3_D) (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ B : Box, FHGR.InB Q B (floorSize Q.s k) →
      hist S (a • z) Q lam (one S.P B lam x (a*B.vol*dot3_D x v)) ≤
      er (2*(δ*a*Q.vol)) * Zfree S (a • z) .open_ Q lam := by
  obtain ⟨t,ht,slope⟩ := ray hg x (half_pos hd)
  have he : 0 < t*δ/8 := by positivity
  obtain ⟨j₀,hj⟩ := lim.1
  filter_upwards [eventually_ge_atTop j₀,
    (lim.2 z).eventually (le_mem_nhds (show q z - t*δ/8 < q z by linarith))] with j hj₀ rate
  have fe := fee_pos j he
  filter_upwards [sup,hj j hj₀ z _ he,scales R j k he,expenses R fe,
    side_est R j z 0 one_pos, J9.quote r j k z fe,J9.quote r j k (z + t • x) fe]
    with n sn ln sc se size out inn
  intro S D Q a lam h B gB
  obtain ⟨Φ,hΦ⟩ := sn
  obtain ⟨geom,low,cost⟩ := sc
  have l := geom B gB
  have hb := size.2.2.2
  have in' := inn _ low
  rw [smul_add,smul_smul] at in'
  have estimate := frame_price hΦ hb (h.wall16 h16) l (out _ low) in'
  have vp : 0 < Q.vol := R8.cube_pos _
  have ap : 0 < a := a_pos (zero_lt_one.trans_le (R.one n)) _
  refine chernoff (t := a*t) hΦ (by positivity) ?_ ?_
  · have sn : 0 ≤ J9.seam S.P.τ * D^2 := by
      have := S.P.hτ; unfold J9.seam; positivity
    change J9.fee j (t*δ/8) * TR S.P D ≤ _ * (a^2*Q.vol) at cost
    have ss : J9.seam S.P.τ * D^2 + 5 ≤ J9.fee j (t*δ/8) * TR S.P D := se.1
    linarith only [cost,ss,sn]
  · have wall := h.near
    rw [FH.KQ.low_iff] at wall
    have lower := EReal.coe_le_coe_iff.1
      (ln.1.trans_eq (open_real (fixed (R.ok n) h0 hΦ) hb (dIdx D j)).symm)
    refine estimate.trans (le_trans ?_ (mul_le_mul_left' wall _))
    rw [er_exp]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans
      (arith ht hd (F8.volume_nn _) (subvol l) slope rate cost se.1) ?_))
    exact add_le_add le_rfl (sub_le_sub lower le_rfl)

end FH.J11
#print axioms FH.J11.positive_moment
