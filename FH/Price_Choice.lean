/-
An admissible advance choice of the C.4 constants with spare flag
allowance. The path model prefix remains literally equal. All clocks,
marks, widths, slopes and the initial family are unchanged.
-/
import FH.Price_Iter
import FH.CN_OutB
open MeasureTheory FH.C FH.HI FH.PA FH.R6
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Price
open Classical
variable {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)

def adjust (c : Cst) := {c with c₀ := c.c₀ / 2, ccl := c.ccl / 2}

def spare : CstF := fun F f l r e => adjust (cst F f l r e)

theorem ok {c : Cst} (hc : c.Ok) : (adjust c).Ok := by
  refine ⟨?_,hc.k,hc.v,hc.K1,hc.r,hc.n,hc.P,hc.s,hc.pos⟩
  show 0 < c.c₀ / 2 ∧ c.c₀ / 2 ≤ c.ccl / 2 / 2
  constructor <;> linarith [hc.c0.1,hc.c0.2]

theorem joint [FHGR.U.Item3] {Cf : ℝ → ℝ} {t : Fix3 → Thr}
    (hb : CstB6 Cf D cst t) (hl : FH.CN.CstLC D cst t) :
    CstB6 Cf D (spare cst) t ∧ FH.CN.CstLC D (spare cst) t ∧
    ∀ F, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ q, q.Ok F (t F) →
      (cq (spare cst) F q).ccl ≤ 1/2 := by
  constructor
  · obtain ⟨Cv,hv,he⟩ := hb
    refine ⟨Cv,hv,?_⟩
    intro F hF hτ
    obtain ⟨C4,h4,ha⟩ := he F hF hτ
    refine ⟨C4,h4,?_⟩
    intro q hq
    obtain ⟨⟨⟨hc,hv',h4'⟩,hr⟩,hn⟩ := ha q hq
    exact ⟨⟨⟨ok hc,hv',h4'⟩,hr⟩,hn⟩
  constructor
  · intro F hF hτ q hq
    obtain ⟨a,d,e⟩ := hl F hF hτ q hq
    refine ⟨a,?_,e⟩
    change (cq cst F q).ccl / 2 ≤ 1
    linarith
  · intro F hF hτ q hq
    exact div_le_div_of_nonneg_right (hl F hF hτ q hq).2.1 (by norm_num)

theorem potential (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (k : ℕ) :
    (stB D b (spare cst) F q μ m d J hor g k).1 = (stB D b cst F q μ m d J hor g k).1 :=
  (iterate (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))
    (cq (spare cst) F q) (cq cst F q) rfl q.R₀ k).1

theorem torus (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) (y : FHG.Fld) (g : ℝ) :
    prefTB D b (spare cst) F q μ m d J k y g = prefTB D b cst F q μ m d J k y g := by
  unfold prefTB valB
  rw [potential]

theorem preserved : prefB D b (spare cst) = prefB D b cst := by
  funext F q μ m k y g
  exact torus b cst F q μ m _ _ k y g

end FH.RiskH.Price
#print axioms FH.RiskH.Price.joint
#print axioms FH.RiskH.Price.preserved
