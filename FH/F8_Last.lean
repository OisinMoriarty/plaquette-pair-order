/-
Numerical endpoint of F.4. At the initial mesh the bare bound suffices
either for a narrow piece or for a slope already beyond the test.
-/
import FH.F8_Scale
import FH.F8_Leaves
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG (Fix3 Model Par Thr prm Pref)
variable {F : Fix3} {q : Par} {t : Thr} {K Cb C0 B u w g a E : ℝ} {b : Fin 3 → ℝ}

theorem initial_cost (hq : q.Ok F t) (h0 : 0 ≤ C0) (hb : Cb + 1 ≤ B)
    (pw : 0 < w) (k : w*g ≤ K) (pu : 0 < u) (pa : 0 < a)
    (d : C0 / a^2 ≤ q.Df) (bad : ¬ (4*u ≤ w ∧ FHG.n3 b ≤ a)) :
    C0*(q.ε₀+g) ≤ (B-Cb) * FHG.n3 b^2 + C0*(4*u+K)/w := by
  have ep := hq.e0.1
  have eq := hq.e0.2.2
  by_cases j : 4*u ≤ w
  swap
  · have e1 : q.ε₀ ≤ 1 := by nlinarith [hq.Df.2]
    exact pay pw h0 (by linarith) (by nlinarith)
  have r : a ≤ FHG.n3 b := le_of_not_ge (fun l => bad ⟨j,l⟩)
  have y := (div_le_iff₀ (by positivity : 0 < a^2)).mp d
  have z : C0*q.ε₀ ≤ a^2 := by
    linarith only [mul_le_mul_of_nonneg_right y ep.le,mul_le_mul_of_nonneg_right eq (sq_nonneg a)]
  have l := z.trans ((pow_le_pow_left₀ pa.le r 2).trans
    (le_mul_of_one_le_left (sq_nonneg (FHG.n3 b)) (show 1 ≤ B-Cb by linarith)))
  rw [mul_add]
  refine add_le_add l ?_
  rw [le_div_iff₀ pw]
  linarith only [mul_le_mul_of_nonneg_left k h0, mul_nonneg h0 pu.le]

theorem last_cost (h : F.Ok) (p : 0 < u) (l : u ≤ w) (c0 : 0 ≤ C0)
    (c : 8*C0 ≤ E) (b₁ : B+1 ≤ Cb)
    (z : w ≤ 8*u ∨ C0 * (u^F.σ/u) ≤ FHG.n3 b^2) (P : Params) :
    dens (main P B b) C0 F.σ u ≤ dens (main P Cb b) E F.σ w := by
  have sw := p.trans_le l
  have f := mul_le_mul_of_nonneg_right b₁ (sq_nonneg (FHG.n3 b))
  unfold dens main
  rcases z with z|z
  · have r := grow (show 0 < F.σ from h.x.g11.1) p l z c0 c
    rw [wt sw] at r
    linarith only [f,r,sq_nonneg (FHG.n3 b)]
  · have n : 0 ≤ E := by linarith
    linarith only [z,f,show 0 ≤ E*(w^F.σ/w) by positivity]

theorem finish {Q : Box} {P : Params} {Z : ℝ≥0∞} (hw : 1 ≤ w)
    (z : Z ≤ er (Real.exp (dens (main P B b) E F.σ w * Q.vol))) :
    upper Z (P.p * Q.vol + B * FHG.sq3 b * Q.vol + E * (Q.vol * w ^ (-1+F.σ))) := by
  apply FH.K.up_iff.2
  refine z.trans_eq ?_
  unfold dens main FHG.sq3
  rw [wt (show 0 < w by linarith)]
  congr 2
  ring

end FH.F8
#print axioms FH.F8.last_cost
#print axioms FH.F8.initial_cost
