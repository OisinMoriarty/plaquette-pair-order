/-
Induct through the actual paired tests. All finite and small-radius stages
are discharged without the sliced comparison. Only the earlier stages are
available at each use of the residual hypothesis.
-/
import FH.Clip_NP_Rim_Close
import FH.Clip_NP_Inset_Bridge
import FH.Price_Through
open MeasureTheory FH.C FH.PA FH.R6 FH.R6.CN FH.HI
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Classical
open FHGR.U (Adm3)
open FH.RiskH.Tests (Scales)
open FH.RiskH.Price (spare)
variable {D : Local} {b : SBas D} {cst : CstF}
  {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}

def Outside (low : Bool) (N : ℕ) (s : Data) : Prop :=
  ∀ k : ℕ, N < k → 684 < k → s.q.R₀ ^ 58 < s.R k →
    (∀ j ≤ k, s.LC j) → (∀ j < k, General.Good s j) →
    ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
      sliced low s k d J hor

theorem stages {s : Data} {low : Bool} {k N : ℕ} (hD : s.D.Good)
    (hv : s.Valid) (hc : Scales s) (half : s.c.ccl ≤ 1/2)
    (hr : s.F.rh ^ N ≤ s.q.R₀) (hρ : 1 ≤ s.F.rh)
    (lc : ∀ j ≤ k, s.LC j) (out : Outside low N s) :
    General.Good s k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∀ j < k, General.Good s j := fun j hj =>
      ih j hj (fun i hi => lc i (by omega))
    intro d J _ _ hor hp
    refine ⟨(General.cover s.g d J s.P hor).c12.mpr ?_, Inset.lower hv prev (lc k le_rfl) hp hor⟩
    by_cases hs : Window.Short s k
    · have room : Window.Room s := by
        have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hv.hs
        unfold Window.Room
        linarith only [u,half]
      intro V e _
      exact (Window.stages hD hv hc lc hs room d J hor hp).C12 V e
    · have hk : N < k := lt_of_not_ge (fun h => hs (Window.finite_radius hv hr h hρ))
      have hb : 684 < k := lt_of_not_ge (fun h => hs (Window.first hv h))
      exact sufficient low hv hp hc prev (out k hk hb (lt_of_not_ge hs) lc prev d J hor hp)

variable [FHGR.U.Item3]

def Large (low : Bool) (N : ℕ) (D : Local) (b : SBas D) (cst : CstF)
    (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop :=
  ∀ A > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ μ m S g, 1 ≤ S → InI (FH.P.modelP0 D) F q S μ →
      Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 →
    let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
    s.Valid → Scales s → s.c.ccl ≤ 1/2 → Outside low N s

theorem to_test {low : Bool} {N : ℕ} (hD : D.Good)
    (hc : CstB6 FH.R6.CN.C40 D cst t1)
    (hl : FH.CN.CstLC D cst t1) (hch : FH.CN.ChT D b cst t3)
    (u : Large low N D b (spare cst) rk t4) :
    ∃ t, SimplePath.TestBridge D b (spare cst) rk t := by
  obtain ⟨hc',_,hm⟩ := Price.joint cst hc hl
  obtain ⟨tv,hs⟩ := Window.scope hD hc' (Window.preserved_charts hch)
  refine ⟨fun F => ((tv F).sup (t1 F)).sup
    ((t4 F).sup ⟨0,fun _ _ _ _ => F.rh ^ N,1,one_pos⟩),?_⟩
  intro A hA F hF ht q hq hcl μ m S i g hS hI hsμ g0 g1 d J _ _ hor ed eJ hd hJ hLC k hk
  let s : Data := ⟨D,b,spare cst,F,q,μ,m,g,A,rk⟩
  obtain ⟨hv,hsc⟩ := hs A hA rk F hF ht q hq.left.left hcl μ m S g hS hI hsμ g0 g1
  have h : s.Valid := hv
  have hp : s.Period i d J := ⟨ed,eJ,by rw [h.he];exact hd,by rw [h.he];exact hJ⟩
  have half : s.c.ccl ≤ 1/2 := hm F hF ht q hq.left.right
  have large : Outside low N s :=
    u A hA F hF ht q hq.right.left μ m S g hS hI hsμ g0 g1 hv hsc half
  have good := stages (k:=k) hD h hsc half hq.right.right.R.2 hF.ok.s.2.1.le
    (fun j hj => hLC j (hj.trans hk)) large
  exact (General.cover s.g d J s.P hor).c12.mp (good d J hor (hp.lower h hk)).C12

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.stages
#print axioms FH.RiskH.NP.Rim.to_test
