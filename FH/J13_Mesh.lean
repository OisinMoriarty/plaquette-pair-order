/- Choose an admissible scale on the entire unit tilt ball. The error
   at the selected scale is charged to the field or to the width. -/
import FH.J8_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J13
open FH FH.DR FH.R8 FH.R8.Q FH.F8
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params}
  {P₀ : Params} {c : DConst} {A : PriorPreds}
  {w a C B e D T : ℝ}
  {lam : Record} {b : V3_D} {n k : ℕ}


lemma small (h : ExpOk P) (hw : 1 ≤ w)
    (stop : ¬(4 * (mesh 0:ℝ) ≤ w ∧ a ≤ DT.rad P (mesh 0))) :
    1 ≤ 1024 * (a^2 + w^(-1+P.σ)) := by
  have wp : 0 < w := by linarith
  rcases not_and_or.1 stop with q|q
  · have le : w ≤ 1024 := by norm_num [mesh,b₀] at q; linarith
    have hh := Real.rpow_le_rpow_of_exponent_le hw
      (show -1 ≤ -1+P.σ by linarith [h.σpos])
    rw [Real.rpow_neg_one] at hh
    have low : 1 ≤ 1024 * w⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ wp]; linarith
    linarith [sq_nonneg a]
  · have hh := rad_lower (n:=mesh 0) h (by decide) (by decide) (by decide) (le_of_not_ge q)
    have low := Real.rpow_le_rpow_of_exponent_le (mesh_one 0)
      (show -1 ≤ P.σ-1 by linarith [h.σpos])
    rw [Real.rpow_neg_one] at low
    have ll := low.trans hh
    norm_num [mesh,b₀] at ll
    linarith [Real.rpow_nonneg wp.le (-1+P.σ)]

lemma window (h : ExpOk P) (hw : 1 ≤ w) (a : ℝ) :
    1 ≤ 1024 * (a^2+w^(-1+P.σ)) ∨
    ∃ i : ℕ, 4*(mesh i:ℝ) ≤ w ∧ a ≤ DT.rad P (mesh i) ∧
      (mesh i:ℝ)^P.σ/(mesh i:ℝ) ≤ 8*(a^2+w^(-1+P.σ)) := by
  by_cases q : 4 * (mesh 0:ℝ) ≤ w ∧ a ≤ DT.rad P (mesh 0)
  swap
  · exact Or.inl (small h hw q)
  have p (i : ℕ) : 0 < mesh i := by exact_mod_cast mesh_pos i
  obtain ⟨i,-,hw',ha,u⟩ := select_mesh (fun x => a ≤ x^(-(P.γ+P.δ))) q.1
    (by simpa only [rad_val h (p _)] using q.2)
  refine Or.inr ⟨i,hw',by rwa [rad_val h (p i)],?_⟩
  have hp := mesh_pos i
  rcases u with le|le
  · have g := grow h.σpos hp (by linarith : (mesh i:ℝ) ≤ w) le zero_le_one
      (by norm_num : (8:ℝ)*1 ≤ 8)
    linarith [sq_nonneg a]
  · have lo : DT.rad P (mesh (i+1)) ≤ a := by
      rw [rad_val h (p _),mesh_succ]
      push_cast
      exact le_of_not_ge le
    have g := rad_lower h (p i) (p _) (by rw [mesh_succ];omega) lo
    rw [show P.σ - 1 = -1+P.σ by ring,wt hp] at g
    have wp := zero_le_one.trans hw
    linarith [sq_nonneg a,Real.rpow_nonneg wp (-1+P.σ)]

end FH.J13
#print axioms FH.J13.window
