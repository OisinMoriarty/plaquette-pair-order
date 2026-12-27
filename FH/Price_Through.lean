/-
The original LCrS conclusion for any prescribed finite number of
stages, and throughout the polynomial radius window. The threshold
is uniform in the price Clow. There is no dependence on an energy
projection assumption or on a conditional exterior lift.
-/
import FH.Price_Choice
import FH.Window_Scope
open MeasureTheory FH.C FH.PA FH.R6 FH.R6.CN FH.HI
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open Classical
open FHGR.U (Adm3)
open FH.RiskH.Tests
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF}
  {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr}

open FHGR.U (LC2)
open FH.RiskH.Price (spare)
def Through (N : ℕ) (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ),
  (i ≤ N ∨ i ≤ 684 ∨ FHG.Rj F q i ≤ q.R₀ ^ 58) → 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, LCrS (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl (Clow + 1)

theorem preserved_charts (h : FH.CN.ChT D b cst t3) :
    FH.CN.ChT D b (spare cst) t3 := h

omit [FHGR.U.Item3] in
theorem finite_radius {s : Data} (hv : s.Valid) {N j : ℕ} (hR : s.F.rh ^ N ≤ s.q.R₀)
    (hj : j ≤ N) (hρ : 1 ≤ s.F.rh) : Short s j := by
  unfold Short
  rw [hv.he,FHG.Rj]
  have hq := hv.h1
  have hh : s.F.rh ^ j ≤ s.q.R₀ := (pow_le_pow_right₀ hρ hj).trans hR
  refine (mul_le_mul_of_nonneg_left hh (by linarith)).trans ?_
  rw [← pow_two]
  exact pow_le_pow_right₀ hq (by norm_num)

theorem through (hD : D.Good) (hc : CstB6 FH.R6.CN.C40 D cst t1)
    (hl : FH.CN.CstLC D cst t1) (hch : FH.CN.ChT D b cst t3) (N : ℕ) :
    ∃ t : Fix3 → Thr, Through N D b (spare cst) rk t := by
  obtain ⟨hc',_,hm⟩ := Price.joint cst hc hl
  obtain ⟨tv,hs⟩ := scope hD hc' (preserved_charts hch)
  refine ⟨fun F => ((tv F).sup (t1 F)).sup ⟨0,fun _ _ _ _ => F.rh ^ N,1,one_pos⟩,?_⟩
  intro A hA F hF ht q hq hcl μ m S i g hi hS hI hsμ g0 g1 d J _ _ hor ed eJ hd hJ hLC k hk
  let s : Data := ⟨D,b,spare cst,F,q,μ,m,g,A,rk⟩
  obtain ⟨hv,hsc⟩ := hs A hA rk F hF ht q hq.left.left hcl μ m S g hS hI hsμ g0 g1
  have h : s.Valid := hv
  have hp : s.Period i d J := ⟨ed,eJ,by rw [h.he];exact hd,by rw [h.he];exact hJ⟩
  have hshort : Short s i := by
    rcases hi with hi|hi|hi
    · exact finite_radius h hq.right.R.2 hi hF.ok.s.2.1.le
    · exact first h hi
    · unfold Short
      rw [h.he]
      exact hi
  have room : Room s := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) h.hs
    have h2 : s.c.ccl ≤ 1/2 := hm F hF ht q hq.left.right
    unfold Room
    linarith
  have good := stages hD h hsc (fun j hj => hLC j (hj.trans hk)) (short_mono h hshort hk) room
  exact good d J hor (hp.lower h hk)
end FH.RiskH.Window
#print axioms FH.RiskH.Window.through
