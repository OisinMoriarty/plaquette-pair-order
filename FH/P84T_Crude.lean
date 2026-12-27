/-
(B16) with the skew factor and all pins kept: a crude upper bound for the
local kernel of a graph without flags, as a multiple of `g^|net|`.
-/
import FH.P84T_All
import FH.Gc7_Rate
import FH.Sc7_Kernel
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.BP (E)
open FH.Tm7 (boosted)
open FHG (Fld)

variable {Q : Box} {G : FHG.Graph} {P : Params} {H : ℝ≥0∞} {g ε : ℝ} {y : Fld} {Φ : FHG.MPot}
  {r : Record}

theorem bill_nil (q a : ℝ) {n : ℕ} (ts : Fin n → ℝ) : 0 ≤ FH.BP.bill q a [] ts :=
  (Nat.cast_nonneg _).trans (FH.BP.bill_ge q a [] ts)

/-- the kernel at pin rate one -/
theorem unit_kernel (p : |P.μ| ≤ 2) (v : |P.ν| ≤ 6) (hy : y.nm ≤ 1/4)
    (hc : Q.IsCube) (d₀ : 256 ≤ Q.s) (d₁ : 1202*FH.BP.speed (boosted P).τ ≤ Q.s)
    {Ψ : History → ℝ} (hh : ∀ x, |Ψ x| ≤ 3*Q.vol) (w w' : Word) (pres : List Timed) :
    kernelF P 1 y.vec Ψ Q w w' pres (FHG.skewF y) ≤ E (FH.BP.overhead (boosted P).τ 49 * Q.s^3) := by
  have T := (boosted P).hτ
  have s0 : 0 < Q.s := by linarith
  have k := FH.Sc7.kernel (P:=P) (Q:=Q) (g:=1) (y:=y) (Ψ:=Ψ) (w:=w) (v:=w') (pres:=pres)
    (f:=fun _ => 1) (q:=FH.BP.gap Q.s) (C:=0) (l:=FH.BP.speed (boosted P).τ*Q.s^2) (L:=[])
    p v zero_le_one le_rfl hy hh (FH.BP.gap_pos s0)
    (mul_pos (FH.BP.speed_pos T) (by positivity))
    (by
      refine le_trans ?_ (FH.BP.slot_small hc (by linarith) T d₁)
      have g0 := FH.BP.gap_pos s0
      have sp := FH.BP.speed_pos T
      gcongr
      exact List.length_nil ▸ Nat.zero_le _)
    (FH.BP.damping hc d₀ (FH.Tm7.fields hy).1 (boosted P))
    (fun n ts ev _ _ _ => by
      have z := bill_nil (FH.BP.gap Q.s) Q.t0 ts
      unfold E
      rw [zero_add]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp z))
  simp only [mul_one] at k
  refine k.trans (FH.BP.E_le ?_)
  have V : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  linarith [FH.BP.over hc d₀ (boosted P) 49]

/-- pins: at least `|net|` of them are present in every history that counts -/
theorem pinned (g0 : 0 < g) (g1 : g ≤ 1) (gr : FHG.GraphOk Q G) (ad : Admitted P H Q r)
    (pr : r.caps.Perm (FHG.capsOf actual Q G)) (Ψ : History → ℝ) (f : FreeList → ℝ≥0∞) :
    FHG.er (g^FHG.nSrc Q G) * kernelF P g y.vec Ψ Q r.wlo r.whi (FHG.presG Q r G) f ≤
      FHG.er g ^ (netCount Q r).natAbs * kernelF P 1 y.vec Ψ Q r.wlo r.whi (FHG.presG Q r G) f := by
  unfold kernelF
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ts => ?_
  change _ * (_ * _) ≤ _ * (_ * _)
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_right' ?_ _
  by_cases z : weight P g y.vec Ψ Q r.wlo r.whi (FHG.presG Q r G) ts ev = 0
  · rw [z,mul_zero]; exact zero_le _
  have c := FH.U.pins_ge (rk:=FH.W.rkF (K.rkK b₀)) ((FH.T.graphOk_iff _ _).1 gr)
    (by rw [FH.T.capsOf_eq]; exact pr) ad.2.1 (fun a i => (ad.1 a i).1)
    (by rw [FH.T.presG_eq]; exact z)
  rw [FH.T.nSrc_eq] at c
  have t := FH.Gc7.rate P 1 (Real.log g) y.vec Ψ Q r.wlo r.whi (FHG.presG Q r G) ts ev
  rw [one_mul,Real.exp_log g0] at t
  have e : E (Real.log g * FH.Gc7.pins ev) = FHG.er (g^FH.B.nPin ev) := by
    unfold E
    rw [mul_comm,FH.Gc7.pins,Real.exp_nat_mul,Real.exp_log g0]
    rfl
  rw [t,e,mul_comm (weight _ _ _ _ _ _ _ _ _ _),← mul_assoc]
  refine mul_le_mul_right' ?_ _
  unfold FHG.er
  rw [← ENNReal.ofReal_mul (by positivity),← pow_add,← ENNReal.ofReal_pow g0.le]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one g0.le g1 (by omega))

/-- the crude upper bound -/
theorem crude [FHGR.U.Item3] (p : |P.μ| ≤ 2) (v : |P.ν| ≤ 6) (hy : y.nm ≤ 1/4)
    (soft : Soft ε Φ) (e0 : 0 ≤ ε)
    (hc : Q.IsCube) (d₀ : 256 ≤ Q.s) (d₁ : 1202*FH.BP.speed (boosted P).τ ≤ Q.s)
    (g0 : 0 < g) (g1 : g ≤ 1) (gr : FHG.GraphOk Q G) (ad : Admitted P H Q r)
    (pr : r.caps.Perm (FHG.capsOf actual Q G)) :
    FHG.Zw actual P g y.vec Φ .open_ Q r G H [] (fun l => FHG.skewF y l * ask P H Q r G none l) ≤
      E (24*FHG.nFull Q G - fullCharge Q G + FH.BP.overhead (boosted P).τ 49*Q.s^3) *
        FHG.er g ^ (netCount Q r).natAbs := by
  have hh : ∀ x, |FHG.PhiOnM Φ Q .open_ G.marks x| ≤ 3*Q.vol := fun x =>
    FH.Sc7.incident hc e0 soft.small soft.norm soft.empty .open_ G.marks x
  have k := unit_kernel p v hy hc d₀ d₁ hh r.wlo r.whi (FHG.presG Q r G)
  have q := (pinned (y:=y) g0 g1 gr ad pr (FHG.PhiOnM Φ Q .open_ G.marks) (FHG.skewF y)).trans
    (mul_le_mul_left' k _)
  have x : FHG.edgeX Q 1 G (fun _ => y.vec) ≤ 24*FHG.nFull Q G := by
    have x := FH.U.edgeX_leF ((FH.T.graphOk_iff _ _).1 gr) (FH.Tm7.fields hy).1
    rw [FH.T.edgeX_eq] at x
    refine x.trans_eq ?_
    change (∑ e : Fin G.E, if FH.Full Q (FH.T.tG G) e then (24:ℝ) else 0) = _
    simp only [FH.T.full_eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold FHG.nFull
    ring
  have u : (fun l => (([] : List FHG.Flag).map fun F => F.prob actual P H ⟨Q,r,G,l,false⟩).prod *
      (FHG.skewF y l * ask P H Q r G none l)) = FHG.skewF y := by
    funext l
    simp [ask]
  unfold FHG.Zw FHG.ZG
  rw [u]
  have s : FHG.er (g^FHG.nSrc Q G * Real.exp (FHG.edgeX Q 1 G fun _ => y.vec)) =
      E (FHG.edgeX Q 1 G fun _ => y.vec) * FHG.er (g^FHG.nSrc Q G) := by
    unfold E FHG.er
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
  rw [s,mul_assoc]
  refine (mul_le_mul_left' (mul_le_mul_left' q _) _).trans ?_
  rw [mul_left_comm (E _) (FHG.er g ^ _),mul_left_comm _ (FHG.er g ^ _),mul_comm (FHG.er g ^ _)]
  refine mul_le_mul_right' ?_ _
  change E _ * (E _ * E _) ≤ _
  rw [← FH.BP.E_add,← FH.BP.E_add]
  refine FH.BP.E_le ?_
  change -(fullCharge Q G) + (([] : List FHG.Flag).map _).sum + _ ≤ _
  rw [List.map_nil,List.sum_nil]
  linarith

#print axioms unit_kernel
#print axioms pinned
#print axioms crude
end P84T
