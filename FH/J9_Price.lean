/- Apply the macroscopic rectangle bound to all 26 boxes, with the
   exact coefficient on the missing volume and an explicit surface loss. -/
import FH.J9_Box
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.BR (evs bdC)
open FH.HX.Cu.KQ (SC)
variable {r M p E : ℝ}

def Quote (S : State) (b : V3_D) (r M p E : ℝ) : Prop :=
  ∀ Q : Box, Span Q r M → openSup S 16 Q b ≤ ((p * Q.vol + E : ℝ) : EReal)

lemma one_upper (h : FH.KQ.Sup S Φ) (q : Quote S b r M p E) (sp : Span Q r M) :
    (16:ℝ≥0∞)^Q.sites.card * SC S.P 0 b Φ Q (Unrestricted 16 Q) ≤
    er (Real.exp (16 * (Q.sites.card : ℝ) + (p*Q.vol + E))) := by
  rw [← er_exp]
  refine mul_le_mul' ?_ (iSup₂_le fun l hl => ?_)
  · rw [mul_comm (16:ℝ),Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
    have u := ENNReal.ofReal_le_ofReal (show (16:ℝ) ≤ Real.exp 16 by
      linarith [Real.add_one_le_exp (16:ℝ)])
    exact pow_le_pow_left₀ (zero_le _) (by simpa using u) _
  · rw [← FH.KQ.zfree_zo h]
    exact K.up_iff.1 (le_trans (le_iSup₂_of_le l hl le_rfl) (q _ sp))

lemma other_vol (h : Layout Q B r M) :
    ∑ i ∈ blocks.erase center, (Bx Q B 1 i).vol = Q.vol - B.vol := by
  obtain ⟨_,D,_⟩ := h.partition
  have z := Finset.add_sum_erase blocks (fun i => (Bx Q B 1 i).vol) has_center
  dsimp only at z
  rw [D.vol,show Bx Q B 1 center = B from if_pos rfl] at z
  linarith

lemma layout_price (h : FH.KQ.Sup S Φ) (q : Quote S b r M p E)
    (g : Layout Q B r M)
    (hw : ((∑ i ∈ blocks, (Bx Q B 1 i).sites.card : ℕ) : ℝ) ≤ 9*M^2) :
    (∏ i ∈ blocks.erase center, (16:ℝ≥0∞)^(Bx Q B 1 i).sites.card *
      SC S.P 0 b Φ (Bx Q B 1 i) (Unrestricted 16 (Bx Q B 1 i))) ≤
    er (Real.exp (16 * (9*M^2) + (p*(Q.vol-B.vol) + 26*E))) := by
  refine le_trans (Finset.prod_le_prod' (s := blocks.erase center) fun i _ =>
    one_upper h q (g.span i)) ?_
  rw [show (∏ i ∈ blocks.erase center, er (Real.exp (16 * ((Bx Q B 1 i).sites.card:ℝ) +
          (p * (Bx Q B 1 i).vol + E)))) =
      er (Real.exp (∑ i ∈ blocks.erase center, (16 * ((Bx Q B 1 i).sites.card:ℝ) +
          (p * (Bx Q B 1 i).vol + E)))) from FHGR.er_exp_sum _ _]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    other_vol g,Finset.sum_const,nsmul_eq_mul,count]
  have x : (∑ i ∈ blocks.erase center, ((Bx Q B 1 i).sites.card:ℝ)) ≤ 9*M^2 := by
    push_cast at hw
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _).trans hw
  push_cast
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

def seam (τ : ℝ) := (28+1056*τ) * 9

lemma seam_price (h : FH.KQ.Sup S Φ) (q : Quote S b r M p E)
    (g : Layout Q B r M) {C : Finset Site}
    (hd : ((∑ i ∈ blocks, (bdC (Bx Q B 1 i)).card : ℕ) : ℝ) ≤ 6 * (9*M^2))
    (he : ((evs C).card : ℝ) * (Q.t1 - Q.t0) ≤ 528 * (9*M^2))
    (hw : ((∑ i ∈ blocks, (Bx Q B 1 i).sites.card : ℕ) : ℝ) ≤ 9*M^2) :
    er (Real.exp (2 * ((∑ i ∈ blocks, (bdC (Bx Q B 1 i)).card : ℕ) * S.P.ε₀))) *
    er (Real.exp (2*S.P.τ*(evs C).card * (Q.t1-Q.t0))) *
    (∏ i ∈ blocks.erase center, (16:ℝ≥0∞)^(Bx Q B 1 i).sites.card *
      SC S.P 0 b Φ (Bx Q B 1 i) (Unrestricted 16 (Bx Q B 1 i))) ≤
    er (Real.exp (p*(Q.vol-B.vol) + 26*E + seam S.P.τ * M^2)) := by
  refine (mul_le_mul_left' (layout_price h q g hw) _).trans ?_
  rw [er_exp,er_exp]
  have hτ := S.P.hτ
  have x := (mul_le_of_le_one_right (Nat.cast_nonneg _) h.2.small).trans hd
  have y := mul_le_mul_of_nonneg_left he (show 0 ≤ S.P.τ from hτ.le)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by unfold seam; linarith only [x,y]))

end FH.J9
#print axioms FH.J9.seam_price
