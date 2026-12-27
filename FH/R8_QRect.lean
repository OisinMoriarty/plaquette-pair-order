/-
FH.R8_QRect. Upper bound for all the exterior blocks used in the
comparison. Its coefficient B is chosen prior to the subdivision index.
-/
import FH.R8_QScale
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U FH.F8
open FHG (Model Fix3)
variable {P₀ : Params} {S : State} {C₀ C₂ C B e D u a p T : ℝ}

lemma coeff_nonneg (hσ : 0 < P₀.σ) (hc : 0 < C₀) (C₂ : ℝ) :
    0 ≤ coeff P₀ C₀ C₂ := by
  have := P₀.hτ
  exact plainC_nn hσ (by unfold budget; positivity) (by unfold FH.F8.seam; positivity)

lemma price_num {str : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (z : V3_D)
    (hp : pressure S str ≤ S.P.p + e * a ^ 2)
    (hu : u^S.P.σ/u ≤ (1 + 4 * n3 z ^ 2) * a^2) :
    dens (max S.P.p (pressure S str) + B * n3 (a • z) ^ 2) C S.P.σ u ≤
      S.P.p + a ^ 2 * (e + B * n3 z ^ 2 + C * (1 + 4 * n3 z ^ 2)) := by
  have q : n3 (a • z) ^ 2 = a ^ 2 * n3 z ^ 2 := FHGR.sq3_smul _ _
  have pp := max_le (le_add_of_nonneg_right (mul_nonneg he (sq_nonneg _))) hp
  unfold dens
  rw [q]
  linarith only [pp, mul_le_mul_of_nonneg_left hu hC]

variable {M : Model} {F : Fix3} {Cp : ℝ} {c : DConst} {m : ℕ → FHGR.Mem}
    {U : ℕ → State} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {A : PriorPreds}

theorem Seq.rect [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h : Seq M F Cp c m U g q) (hF : F.Ok)
    (pri : ∀ n, SPrior_D A c (U n) (m n).R)
    (p4 : KQ.P4 A F.X.P₀ c (fun _ _ => True) C₁ C₂) (z : V3_D) :
    ∃ B ≥ 0, ∀ j, ∀ᶠ n in atTop, ∀ Q : Box, Large Q (side (m n).R j / 2) →
      openSup (U n) 16 Q (aR (U n).P (m n).R • z) ≤
      ((((U n).P.p + aR (U n).P (m n).R ^ 2 * B) * Q.vol : ℝ) : EReal) := by
  obtain ⟨Cb, hb, C₀, hc, bare⟩ := bare_price F.X.P₀ c h.pos
  let e := |g 1 0| + 2
  let B := max C₁ Cb
  let T := coeff F.X.P₀ C₀ C₂
  have hT : 0 ≤ T := coeff_nonneg hF.x.g11.1 hc _
  have he : 0 ≤ e := by unfold e; positivity
  have hB : 0 < B := hb.trans_le (le_max_right _ _)
  refine ⟨e + B * n3 z ^ 2 + T * (1 + 4 * n3 z ^ 2), by positivity, fun j => ?_⟩
  filter_upwards [h.scale hF z j, h.pressure_le] with n hn hp
  intro Q lg
  obtain ⟨i, hw, hs, ha, hu⟩ := hn
  have t := h.pt n
  have big : Large Q (mesh i) :=
    ⟨hw.trans lg.1, hw.trans lg.2.1, hw.trans lg.2.2⟩
  refine (rect_price t.ok (pri n) hc t.pot (bare _ t.ok _ (t.fixed h.h0)) p4 ha B
    (le_max_left _ _) (le_max_right _ _) hs big).trans ?_
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right
    (price_num hT he z hp hu) (volume_nn Q))

end FH.R8.Q
#print axioms FH.R8.Q.Seq.rect
