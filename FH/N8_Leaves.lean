/-
FH.N8_Leaves. Bare and exact leaves of the F.4 partition in Part F.
The previous assertion already has the common potential with the
1/100 prefix allowance. No comparison between different prefixes occurs.
-/
import FH.N8_Models
import FH.F8_Bare
import FH.F8_Price
import FH.F8_Transfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.HX.Cu FH.F8 FH.T
local notation "er" => ENNReal.ofReal
variable [FHGR.U.Item3] {rk : RankRule} {X : Fixd} {c : Case} {F : FHG.Fix3}
  {Cs ps : ℝ} {H Ha : ℝ≥0∞} {b : Fin 3 → ℝ}

theorem leaf_bare (rk : RankRule) (X : Fixd) (hc : 0 < X.Cst)
    (pure : PureBound X.P₀.τ X.pst) :
    ∃ Cb > 0, ∃ C0 > 0, ∀ c, FH.U.SPrior rk X c → Bare c.P Cb C0 := by
  obtain ⟨Cb,hb,Hb⟩ := FH.F4.F8 X.P₀.hτ
  obtain ⟨C0,h0,H0⟩ := Hb X.Cst X.Cst hc.le hc.le
  refine ⟨Cb,hb,C0,h0,fun c hp g b Φ d Q l lam w e => ?_⟩
  have w' : FH.F4.InBox Q lam := fun a ha => ⟨(w a ha).2.1,(w a ha).2.2.1.le,(w a ha).2.2.2.1.le⟩
  exact (H0 _ (pok_of_std pure hp) g d.zero b Q d.tilt l Φ d.pot e lam w').1 (fun _ => 1) (fun _ => le_rfl)

/-- Exact cube where the prior P estimate applies. -/
theorem leaf_prior (pri : FH.U.SPrior rk (XF F Cs ps) c)
    {s : ℝ} (hs : 3/2*c.Df ≤ s) (hu : s ≤ (1-F.X.cgap)*c.D)
    (pr : FH.F8.Price F s H Ha) (tilt : FHG.B10 F.X.P₀ s H b)
    {Q : Box} (sq : Q.IsCube) (side : Q.s = s) :
    SS c.P (gOf Ha) b c.Φ Q ≤
      er (Real.exp (1 + (c.P.p * Q.vol + F.X.C₁ * FHG.n3 b ^ 2 * Q.vol + F.X.C₂ * s ^ (2 + c.P.σ)))) := by
  have same : SameP F.X.P₀ c.P := pri.same
  have hi : er (cstar c.P * s ^ c.P.ξ₁) ≤ H := by rw [same_cstar same, same_ξ same]; exact pr.high
  have b9 : B9 c.P s H Ha := by
    refine ⟨?_, pr.window.2⟩
    rw [same_δ same]
    exact pr.window.1
  have b10 : B10 c.P s H b := by
    unfold B10 amp
    rw [same_δ same, same.2.1, same.2.2.2.2.1, same.2.2.2.2.2.1]
    exact tilt
  unfold SS
  refine iSup_le fun lam => iSup_le fun hl => ?_
  have eg : FHGR.U.GraphOk Q FHG.Graph.empty :=
    ⟨⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun v => v.elim0, fun v => v.elim0,
      fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩, fun v => v.elim0, fun v => v.elim0, fun i => i.elim0⟩
  have k := pri.P s hs hu Q H Ha b lam (tX .open_) (tG FHG.Graph.empty) (List.map tF [])
    sq side hi b9 b10 hl trivial ((FH.T.U.graphOk_iff _ _).mp eg) (fun i => i.elim0)
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  rw [zw_eq, zw_open (FH.T.pull rk) _ _ _ b c.Φ .open_ Q hl] at k
  refine (FH.K.up_iff.mp k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  change c.P.p * Q.vol + F.X.C₁ * FHG.n3 b ^ 2 * Q.vol + F.X.C₂ * s ^ (2 + c.P.σ) + 1/100 ≤ _
  linarith

#print axioms leaf_bare
#print axioms leaf_prior
end FH.N8
