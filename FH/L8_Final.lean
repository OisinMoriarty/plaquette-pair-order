/-
Localisation in D.14 (v27, line 3371). All time integrations already occur in L8_Glue and L8_Select. The recursive comparison supplies fixed regular records and thus needs no further time parameters.
-/
import FH.L8_Iter
import FH.DX_D14c
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

theorem core_loc {P₀ : Params} (hfit : Pal.Fits P₀.B)
    (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N) (hstar : c.hstar ≤ 1 / 128) :
    Core_loc P₀ c Pal := by
  have c0 : 0 ≤ cost P₀ Pal + 1 := by linarith [cost_nonneg P₀ Pal]
  refine ⟨300, by norm_num, fun k _ => ⟨cost P₀ Pal + 1, c0, ?_⟩⟩
  intro S hs Q lam a A ext hn he reg ha hA j hB
  have h : ∀ g, |a g| ≤ A + 300 / Q.s ^ 2 := fun g =>
    (ha g).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨W,r,u,vol,ok,low⟩ := iterate hs.toMOk hfit hnum hn he reg h (hA.trans hstar) j hB
  refine ⟨8^j,0,Set.univ,W,fun i _ => r i,u,Set.univ_nonempty,le_rfl,vol,
    fun i => ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1,fun _ _ => (ok i).2.2.2⟩,fun x hx => ?_⟩
  refine le_trans ?_ (low x (hx 0 (Set.mem_univ _)))
  rw [EReal.coe_le_coe_iff]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (sq_nonneg _)) c0) _

end FH.L8
#print axioms FH.L8.core_loc
