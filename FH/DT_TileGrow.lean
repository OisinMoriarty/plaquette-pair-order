/-
Only tile tests at unbounded widths remain in the zero-field sufficient condition.
-/
import FH.DT_TilePlace
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K
namespace Squares
open Classical
variable {P : Params} {m j n : ℕ} {r t x : ℝ} {hm : 0 < m}
  {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}
  {A' C C' C₃ : ℝ}
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

theorem reserve_nn (a : Rows.Shape P m) (j : ℕ) : 0 ≤ reserve P m j := by
  have d := a.pos
  have r := Rows.r_pos a j
  unfold reserve
  positivity

theorem Law0.lift {T : Test} (a : Rows.Shape P m) (u : 0 < C) (v : C ≤ C') (k : Law0 P Φ m o C j T) :
    Law0 P Φ m o C' j T := by
  obtain ⟨X,z,h⟩ := k
  have r := Rows.r_pos a j
  have d := a.pos
  have w := u.trans_le v
  refine ⟨X,fun h hR => (z h hR).trans ?_,h.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right v (reserve_nn a j)))))⟩
  rw [ENNReal.ofReal_mul (show 0 ≤ C*(rj m j/m) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ C'*(rj m j/m) by positivity)]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right v (by positivity))) _

theorem reserve_cost (a : Rows.Shape P m) {R : ℝ} (hj : j ≤ lastLevel P.B m)
    (hr : rj m j ≤ R) : (m:ℝ)^3 ≤ R*reserve P m j := by
  have b : 0 < P.B := by exact_mod_cast (show (0:ℝ)<P.B by linarith [a.B])
  have r : 1 ≤ rj m j := by
    have z := (FH.Fin.lastLevel_spec _ _ b a.side).1
    exact le_trans (show (1:ℝ) ≤ P.B by linarith [a.B]) (z.trans
      (div_le_div_of_nonneg_left a.pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)))
  have f := Real.one_le_rpow r a.σ.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (reserve_nn a j))
  unfold reserve
  rw [← mul_assoc (rj m j),show rj m j * 2^j = m by unfold rj; field_simp]
  nlinarith [mul_le_mul_of_nonneg_left f (show 0 ≤ (m:ℝ)^3 by positivity)]

def coarse (P₀ : Params) (c : DConst) (R : ℝ) :=
  48 + 24*(b₀:ℝ) + (1+|actC P₀ c|+|c.Mp|)*|R|

variable {D R : ℝ} {S : State}

theorem crude_Z (a : Rows.Shape S.P m) (hd : b₀ ∣ m) (hm : 0 < m)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (pf : FHG.PotOkM S.P.ε₀ (Φp S m))
    (hj : j ≤ lastLevel S.P.B m) (hr : rj m j ≤ R) :
    ZperF S.P (tor Φp S) m 0 (fun h => er (Real.exp (2*crude m h))) ≤
      er (Real.exp (S.P.p*(m:ℝ)^3 + coarse P₀ c R*reserve S.P m j)) := by
  have e : (fun h => er (Real.exp (2*crude m h))) =
      fun h => er (Real.exp ((m:ℝ)^3)) * enumX h := by
    funext h
    rw [enumX,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    unfold crude
    ring_nf
  have h0 : Real.sqrt (V3_D.sq (0:V3_D)) ≤ 1/2 := by norm_num [V3_D.sq]
  have w := act_exp hd hm h0 hs pr (tor_size hs pr pf)
  rw [e,zf_smul _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_left' w _) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have f : 1+actC P₀ c-S.P.p ≤ 1+|actC P₀ c|+|c.Mp| := by
    linarith [le_abs_self (actC P₀ c),neg_le_abs S.P.p,hs.pr,le_abs_self c.Mp]
  have z := mul_le_mul f (reserve_cost a hj (hr.trans (le_abs_self R))) (by positivity) (by positivity)
  have n := reserve_nn a j
  unfold coarse
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b₀) n]

theorem small_tests (a : Rows.Shape S.P m) (hd : b₀ ∣ m) (hm : 0 < m)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (pf : FHG.PotOkM S.P.ε₀ (Φp S m))
    (hj : j ≤ lastLevel S.P.B m) (hr : rj m j ≤ R) (o : Site) :
    Law0 S.P (tor Φp S) m o (coarse P₀ c R) j (cutX m hm (trL S.P (rj m j) j)) ∧
    Law0 S.P (tor Φp S) m o (coarse P₀ c R) j (cutX m hm (frozenL (rj m j) j)) := by
  have x : 0 ≤ (1+|actC P₀ c|+|c.Mp|)*|R| := by positivity
  have u : 48 ≤ coarse P₀ c R := by unfold coarse; linarith [Nat.cast_nonneg (α:=ℝ) b₀]
  have v : 24*(b₀:ℝ) ≤ coarse P₀ c R := by unfold coarse; linarith
  have z := crude_Z a hd hm hs pr pf hj hr
  have p := both (o:=o) hd hm hs.d1.nu j u v
  exact ⟨⟨crude m,fun h _ => (p h).1,z⟩,⟨crude m,fun h _ => (p h).2,z⟩⟩
end Squares
end FH.DT
#print axioms FH.DT.Squares.small_tests

