/- D-state zero-pin analogue of F.4uC at arbitrary tilts and widths.
   Both the slope coefficient and the pressure error here are used
   only after the exponents and the test sequence have been fixed. -/
import FH.J13_Param
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J13
open FH FH.DR FH.R8 FH.R8.Q FH.F8
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params}
  {P₀ : Params} {c : DConst} {A : PriorPreds}
  {w a C B e D T : ℝ}
  {lam : Record} {b : V3_D} {n k : ℕ}

variable {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {R : Run A P₀ c}

def Press (S : State) (D C : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → w ≤ D → ∀ b : V3_D, n3 b ≤ 1 →
  ∀ Q : Box, Large Q w → ∀ lam, Unrestricted 16 Q lam →
    Zfree S b .open_ Q lam ≤ er (Real.exp
      ((S.P.p + C * (aR S.P D ^ 2 + n3 b ^ 2 + w ^ (-1+S.P.σ))) * Q.vol))

theorem pressure [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (pos : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hsup : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ) (lim : Density R g q) :
    ∃ C > 0, ∀ᶠ n in atTop, Press (R.S n) (R.D n) C := by
  obtain ⟨Cb,hb,C₀,hc,bare⟩ := bare_price P₀ c pos
  obtain ⟨j₀,hl⟩ := lim.1
  let e := |g j₀ 0| + 2
  let B := max C₁ Cb
  let T := coeff P₀ C₀ C₂
  have hT : 0 ≤ T := coeff_nonneg (J8.exps R).2.2.1 hc _
  have he : 0 ≤ e := by unfold e; positivity
  have hB : 0 < B := hb.trans_le (le_max_right _ _)
  refine ⟨price P₀ c e B T, (lt_of_lt_of_le (by positivity) (le_max_right _ _)),?_⟩
  filter_upwards [hsup,J8.press h0 hsup (hl j₀ le_rfl 0)] with n sn hp
  obtain ⟨Φ,sup⟩ := sn
  intro w hw wr b tilt Q lg lam wall
  have t := R.ok n
  have f := J8.fixed t h0 sup
  rw [add_assoc (aR _ _ ^ 2)]
  rcases window t.exp hw (n3 b) with sm|⟨i,hi,u,cost⟩
  · exact (FH.KQ.crude sup f.mu f.nu tilt (hw.trans lg.2.2) lam).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (pay₁ t sm _ _ _ _) (volume_nn Q))))
  have hs : (mesh i:ℝ) ≤ (1-c.cgap)*R.D n := by
    nlinarith [t.d1.gap.2,R.one n,mesh_pos i]
  have hw' : (mesh i:ℝ) ≤ w := by linarith
  have l : Large Q (mesh i) :=
    ⟨hw'.trans lg.1,hw'.trans lg.2.1,hw'.trans lg.2.2⟩
  refine FH.K.up_iff.1 ((le_iSup₂_of_le lam wall le_rfl).trans
    ((rect_price t (R.prior n) hc sup (bare _ t _ f) p4 u B
      (le_max_left _ _) (le_max_right _ _) hs l).trans ?_))
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right
    (pay₂ he hB.le hT (Real.rpow_nonneg (zero_le_one.trans hw) _) hp cost) (volume_nn Q))

end FH.J13
#print axioms FH.J13.pressure
