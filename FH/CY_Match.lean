/-
C.13 Step 2 on every test and trial count. Charge balance is explicit.
-/
import FH.C_Fin
import FH.C13_All
import FH.CN_OutB
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

def Matched (P : Params) (g g' L : ℝ) : Prop := ∀ s, 1 ≤ s → s ≤ 2*L →
  amp P (FHG.Hof g) s = amp P (FHG.Hof g') s ∧ ¬ Screened P (FHG.Hof g) s ∧ ¬ Screened P (FHG.Hof g') s

theorem height (g0 : 0 ≤ g) (hg : g ≤ Real.exp (-R)) :
    ENNReal.ofReal R ≤ FHG.Hof g := by
  unfold FHG.Hof
  split_ifs with h
  · exact le_top
  have k := Real.log_le_log (lt_of_le_of_ne g0 (Ne.symm h)) hg
  rw [Real.log_exp] at k
  rw [one_div,Real.log_inv]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem matching (hP : FH.B.ExpOk P) (hχ : 0 < χ) (ht : 0 < t) (M₀ : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ g : ℝ, 0 ≤ g → g ≤ Real.exp (-(t*u^χ)) →
      Matched P g 0 (Real.log (2+u)^M₀) := by
  have e : 0 < χ/2 := half_pos hχ
  filter_upwards [C_13_step2 hP e M₀,
    (tendsto_rpow_atTop e).eventually_ge_atTop (1/t), eventually_gt_atTop (0:ℝ)] with u a b p
  intro g g0 hg s s1 s2
  have z : u^(χ/2) ≤ t*u^χ := by
    rw [show u^χ = u^(χ/2) * u^(χ/2) by rw [← Real.rpow_add p];congr 1;ring,←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by rw [div_le_iff₀ ht,mul_comm] at b;exact b)
  obtain ⟨h1,h2⟩ := a _ s ((ENNReal.ofReal_le_ofReal z).trans (height g0 hg)) s1 s2
  obtain ⟨h3,h4⟩ := a (FHG.Hof 0) s (by simp [FHG.Hof]) s1 s2
  exact ⟨h1.trans h3.symm,h2,h4⟩

theorem Matched.tests (h : Matched P g g' R) (a : 1 ≤ Q.s) (b : Q.s ≤ 2*R)
    {lam : Record} (m : netCount Q lam = 0) :
    Admitted P (FHG.Hof g) Q lam ↔ Admitted P (FHG.Hof g') Q lam := by
  obtain ⟨e,s,t⟩ := h Q.s a b
  simp only [Admitted,Passes,test1,m,implies_true,test4,s,t,if_false,test5,test6,test7,TT,e]

theorem Matched.trials (h : Matched P g g' R) (a : 1 ≤ u) (b : u ≤ 2*R) :
    (pmC d J P hor).nT g u = (pmC d J P hor).nT g' u := by
  change ⌈TT P (FHG.Hof g) u ^ 2⌉₊ = ⌈TT P (FHG.Hof g') u ^ 2⌉₊
  rw [TT,TT,(h u a b).1]

theorem Matched.adm (h : Matched P g g' R) {U : CbB d J} (a : 1 ≤ U.1.s)
    (b : U.1.s ≤ 2*R) (m : (pmC d J P hor).net U e = 0) :
    (pmC d J P hor).adm g U e ↔ (pmC d J P hor).adm g' U e := by
  exact and_congr_right' (and_congr_right' (h.tests a b m))

#print axioms matching
#print axioms Matched.adm
end FH.CY
