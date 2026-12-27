/-
FH.Fp21_Item. Application to the canonical rank. The last form explicitly fixes the prior interface.
-/
import FH.Fp21_Final
import FH.I17_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Cs ps : ℝ}
local notation "rk₁" => FH.W.rkF (FH.K.rkK FH.b₀)

/-- F.21 for the actual induction sequence, with the threshold chosen
before that sequence, its limiting pressure and the field. -/
theorem model [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : StdAt (FH.P.modelP D pref) Cs ps) (cq Cq : ℝ) :
    V22.Fixed rk₁ (XF X Cs ps) cq Cq := by
  have y := XF_ok hf.ok hc hp
  have m := FH.K.measOk_of (FH.K.rkK_M b₀)
  have b := FH.K.rkK_ok b₀
  have k : Tools rk₁ := ⟨FH.W.rankOk_of b, local_of (FH.K.rkK_loc _), m⟩
  have f := FH.QG.SH.MF.Tr.R12.f12 b m hD pref hf ht hc hp st
  have h8 := FH.U.B_8_proof rk₁ _ y
  have f17 := FH.U.F_17c_cite y m h8 (FH.W.need_WF k.rank)
    (FH.I17.item hD pref hf ht hc hp st) (FH.U.F_17b_cite y m h8 f)
  obtain ⟨_,_,_,_,_,_,win⟩ := window_model m hD pref hf ht hc st
  obtain ⟨_,d⟩ := data k hf.ok hc hp win f17
  exact fixed_fraction d cq Cq

theorem item [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (b : FH.PA.SBas D) (cst : FH.PA.CstF) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : StdAt (FH.P.modelP D (FH.R6.prefB D b cst)) Cs ps) (cq Cq : ℝ) :
    V22.Fixed rk₁ (XF X Cs ps) cq Cq :=
  model hD (FH.R6.prefB D b cst) hf ht hc hp st cq Cq

theorem use_item [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : StdAt (FH.P.modelP D pref) Cs ps) (cq Cq : ℝ) :
    ∃ t, ∀ cs, FH.U.Sqv rk₁ (XF X Cs ps) t cs → ∀ q, QOk q cq Cq →
      FH.U.GAt (XF X Cs ps) cs q → V22.MarkedAt rk₁ (XF X Cs ps) cs q :=
  model hD pref hf ht hc hp st cq Cq

#print axioms item
#print axioms use_item
end FH.Fp21
