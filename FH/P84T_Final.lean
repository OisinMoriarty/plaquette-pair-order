/-
The terminal cut: at the side 3 D_f/2 one full edge pays for everything.
-/
import FH.P84T_Crude
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.BP (E)
open FH.Tm7 (boosted)
open FH.RiskF (expE)
open FH.P84R (expW paid)
open FHG (Fld Fix3 Par Model prm)
open FHGR (Hof)
open FHGR.U (Adm3 Loc7)

/-- the numbers of the terminal cut -/
structure Crude (P : Params) (C' Df : ℝ) : Prop where
  low : 1024 ≤ 3/2*Df
  rate : 1202*FH.BP.speed (boosted P).τ ≤ 3/2*Df
  pay : 294*(3/2*Df)^(2+3*P.σ) + FH.BP.overhead (boosted P).τ 49*(3/2*Df)^3 +
    C'*Df^(3+7*P.σ) + (3/2*Df)^2 + 25 ≤ Df^4

namespace Arena
variable [FHGR.U.Item3] {M : Model} {X : Fix3} {q : Par} {μ m g Clow C' ε Cs C4 rm D R : ℝ}
  {k d J : ℕ} {y : Fld}

theorem final_cut (hD : D = 3/2*q.Df)
    (loc : Loc7 actual M X q Clow C' μ m k y g D) (cash : Crude (prm M X q μ m) C' q.Df)
    (hR : D ≤ R) (pΛ : q.Df^4 ≤ q.Λ)
    (hμ : |(prm M X q μ m).μ| ≤ 2) (hν : |(prm M X q μ m).ν| ≤ 6) (hy : y.nm ≤ 1/4)
    (e0 : 0 ≤ ε) (g0 : 0 < g) (g1 : g ≤ 1) :
    Final M X q μ m g k y d J ε Cs C4 rm D R := by
  intro c h f e B ih
  have Df0 : 0 < q.Df := by linarith [cash.low]
  have low : 1024 ≤ D := hD ▸ cash.low
  refine opened_exit (mark_dom e) low (by linarith [h.hi]) h.per fun Q p => ?_
  let G := c.localGraph (c.mark e) D
  have gr : FHGR.U.GraphOk Q G := c.A.graph_ok _ p.valid.toCut.cover
  have near := caps_near (Q:=Q) (prm M X q μ m) (Hof g) gr
  have s : Q.s = D := p.fit.side
  have n1 : (1:ℝ) ≤ FHG.nFull Q G := by exact_mod_cast mark_full e p
  have sl : 3*|y.vec 2| ≤ 1 := (h.slack D le_rfl hR).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
      have := h.adm.x.g11.1; unfold Params.δ; linarith))
  have full : fullCharge Q G = (q.Λ+1-3*|y.vec 2|)*FHG.nFull Q G := flat_charge h.charge
  by_cases ex : ∃ r : Record, Admitted c.P c.H Q r ∧ r.caps.Perm (FHG.capsOf actual Q G)
  swap
  · refine (single_zero (e:=none) Q ?_).trans_le (zero_le _)
    rintro ⟨hh,ad⟩
    exact ex ⟨_,ad,List.Perm.of_eq (record_caps hh _ Q)⟩
  obtain ⟨r,ad,pr⟩ := ex
  let κ := 6*(chargesT c.A (c.window (c.mark e) D) Q:ℝ)
  let z := 24*FHG.nFull Q G - fullCharge Q G +
    FH.BP.overhead (boosted (prm M X q μ m)).τ 49*D^3 + C'*q.Df^(3+7*X.σ)
  have price : LocalPrice (prm M X q μ m) (Hof g) g y (M.pref X q μ k y g) Q G [] none (E z) := by
    intro r a p'
    have t := (loc Q r .open_ p.fit.cube s ⟨a,near r a p'⟩ trivial).2.2 (by linarith)
    have u := crude (y:=y) hμ hν hy (h.eΦ ▸ h.pot) e0 p.fit.cube (by linarith)
      (by rw [s,hD]; exact cash.rate) g0 g1 gr.toGraphOk a p'
    rw [s] at u
    refine u.trans ?_
    refine le_trans ?_ (mul_le_mul_left' t _)
    rw [← mul_assoc]
    refine mul_le_mul_right' ?_ _
    change _ ≤ E _ * E _
    rw [← FH.BP.E_add]
    exact FH.BP.E_le (by unfold z; linarith)
  have cut := p.valid.toCut.count
  change _ + FHG.nFull Q G = c.G.E at cut
  have cutR : (p.valid.toCut.after.graph.E:ℝ) + FHG.nFull Q G = c.G.E := by exact_mod_cast cut
  have pr' : Priced p none [] [] (owed q.Λ p.valid.toCut.after.graph + load []) κ (E z) := by
    refine ⟨P84A.centered_of_cube p.local_cut.place p.period p.fit.cube
      (p.fit.side ▸ p.fit.low) (p.fit.side ▸ p.width),
      h.eg ▸ h.rate,h.even,h.loose,?_,?_,?_,?_⟩
    · rw [f]; exact ⟨by simp,by simp,by simp⟩
    · intro F hF; cases hF
    · change c.cost + 6*_ + 3*|c.y.vec 2| * FHG.nFull Q G + fullCharge Q G - _ ≤ _
      rw [full,h.cost,h.ey,f]
      have e' : owed q.Λ c.G = owed q.Λ p.valid.toCut.after.graph - (q.Λ+1)*FHG.nFull Q G := by
        unfold owed; rw [← cutR]; ring
      rw [e']
      have t : 3*|y.vec 2| * FHG.nFull Q G + (q.Λ+1-3*|y.vec 2|)*FHG.nFull Q G =
        (q.Λ+1)*FHG.nFull Q G := by ring
      have l : premiumT (localFlags c.d c.J []) = 0 := by simp [premiumT,localFlags]
      rw [l]
      unfold κ
      linarith
    · rw [h.eP,h.eH,h.eg,h.ey,h.eΦ]
      exact price
  refine contracted p h.pot h.meas pr' ?_ (ih Q p)
  change expE κ * expE z ≤ expW _
  rw [← RiskF.expE_add]
  refine RiskF.expE_le ?_
  let c₀ : Case := ⟨c.P,0,0,0,c.H,c.H,fun _ _ _ => 0,0⟩
  have w := RiskF.cap_test (c:=c₀) ad
  change (r.caps.length:ℝ) ≤ Q.s^(2+3*c.P.σ) at w
  rw [s,pr.length_eq,h.eP] at w
  have a := RiskF.square_fee p.fit.cube s low
  have σ0 : 0 < (prm M X q μ m).σ := h.adm.x.g11.1
  have i : D^2 ≤ D^(2+3*(prm M X q μ m).σ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have b : (chargesT c.A (c.window (c.mark e) D) Q:ℝ) ≤ 49*D^(2+3*(prm M X q μ m).σ) := by
    have w' : ((FHG.capsOf actual Q (Cut.localG c.A (c.window (c.mark e) D))).length:ℝ) ≤
      D^(2+3*(prm M X q μ m).σ) := w
    unfold chargesT; push_cast; linarith
  have pay := cash.pay
  rw [← hD] at pay
  have v : 24*(FHG.nFull Q G:ℝ) - fullCharge Q G ≤ 24-q.Λ := by
    rw [full]
    have o : 1 ≤ q.Df^4 := one_le_pow₀ (by linarith)
    have big : 24 ≤ q.Df^4 := by
      have := le_self_pow₀ (show 1 ≤ q.Df by linarith [cash.low]) (show (4:ℕ) ≠ 0 by decide)
      linarith [cash.low]
    nlinarith [mul_le_mul_of_nonneg_left n1 (show 0 ≤ q.Λ-24 by linarith),
      mul_nonneg (sub_nonneg.mpr sl) (zero_le_one.trans n1)]
  change _ + (_ + _ + _) ≤ _
  change _ + _ + C'*q.Df^(3+7*X.σ) + _ + _ ≤ _ at pay
  unfold κ
  linarith

#print axioms final_cut
end Arena
end P84T
