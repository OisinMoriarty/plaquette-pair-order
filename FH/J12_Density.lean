/- Joint density bound on every translated rectangular test window
   with all widths at least one. -/
import FH.J12_Bounds
import FH.J12_Size
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {x y z' u v' w : ℝ}
open FH.HX.Sh (ind_t ind_f ind_and)


lemma product {i j : ℕ} (x y : Fin i → ℝ≥0∞) (z : Fin j → ℝ≥0∞) :
    (∑ a : Fin i × Fin i × Fin j, x a.1 * (y a.2.1 * z a.2.2)) =
      (∑ a, x a) * ((∑ a, y a) * ∑ a, z a) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]

theorem joint (h : Room Q.s k cp) (o : Site) (x y z : ℝ)
    (hu : 1 ≤ u) (hv : 1 ≤ v') (hw : 1 ≤ w) :
    (∑ i : Draw Q.s k cp, ∫⁻ θ in phases, hit x y z u v' w (plot Q k cp o i θ)) ≤
      Fintype.card (Draw Q.s k cp) * er (major k cp*u*v'*w / Q.s^3) := by
  refine le_trans ?_ ((mul_le_mul' (h.horizontal x o.1 hu)
    (mul_le_mul' (h.horizontal y o.2 hv) (time_sum (nt Q.s k) z hw))).trans (h.total hu hv hw))
  rw [← product]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := setLIntegral_mono' (μ:=volume) mp (fun θ ht => hit_le Q k cp o i x y z u v' w ht)
  rwa [setLIntegral_const,v1,mul_one] at h1

theorem joint_avg (h : Room Q.s k cp) (o : Site) (x y z : ℝ)
    (hu : 1 ≤ u) (hv : 1 ≤ v') (hw : 1 ≤ w) :
    (∑ i : Draw Q.s k cp, ∫⁻ θ in phases, hit x y z u v' w (plot Q k cp o i θ)) /
      Fintype.card (Draw Q.s k cp) ≤ er (major k cp*u*v'*w / Q.s^3) := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact joint h o x y z hu hv hw

end FH.J12
#print axioms FH.J12.joint_avg
