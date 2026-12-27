/-
G.9(c), steps 2 and 3. Remove pins using the stopped tilted comparison, the C.17 tails and the given doubled-rate bound.
-/
import FH.Clip_NP_CY_QProfile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

open FHG (wd Jd Pref TorOk)
open FHGR.U.W
open FH.RiskC
variable {d J : ℕ} {z : Fin 3 → ℝ}

set_option maxHeartbeats 900000 in
theorem pin (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : SimplePath.Paired D₀ b cst rk t4)
    (hc : C10T rk (source b cst)) :
    FHGR.U.W.PinOffS rk (source b cst) := by
  intro F hF hτ Cl hCl
  obtain ⟨T,hT⟩ := Cycle.profile hD h1 hLC h4 hc hF hτ hCl
  refine ⟨T,fun a ha n => ?_⟩
  obtain ⟨k,e⟩ := eventually_atTop.1 (hT a ha ((n+11:ℕ):ℝ) (Nat.cast_nonneg _))
  refine ⟨n+7,k,fun q hq μ m d J z hd v hi hs hz c _ _ t => ?_⟩
  obtain ⟨u,l⟩ := e d hd
  have h := l q hq μ m J z v hi hs hz
  have g0 : 0 ≤ wd F d := (Real.exp_pos _).le
  have r : wd F d ≤ 2*wd F d := by linarith
  have k1 := h _ le_rfl r fun i w =>
    ⟨c _ (.inl rfl) i w,c _ (.inr (.inr rfl)) i w⟩
  have k2 := h _ r le_rfl fun i w =>
    ⟨c _ (.inr (.inl rfl)) i w,c _ (.inr (.inr rfl)) i w⟩
  exact Per.remove (n:=n) (z:=z) (P:=FHG.prm (source b cst) F q μ m) k1 k2 g0 u v t

#print axioms pin
end FH.RiskH.NP.Cycle
