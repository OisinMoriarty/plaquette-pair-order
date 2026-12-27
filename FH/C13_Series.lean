/-
A C17 tail estimate for the actual hypothesis M₀ν > 1 and any fixed inverse power. Constants remain uniform in the starting scale.
-/
import FH.C13_Box
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

variable {ν ρ C m : ℝ}
open FHGR.U

def payment (C ν r : ℝ) := |C| * r ^ (15:ℝ) * Real.exp (-(r^ν))

theorem rapid (hν : 0 < ν) (ha : 1 < a*ν) (hm : 0 ≤ m) (R : ℝ) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ R ≤ Real.log (2+s)^a ∧
      ∀ r, Real.log (2+s)^a ≤ r → Real.exp (-(r^ν / 2)) ≤ s^(-m) := by
  have h₀ : 0 < a := by by_contra! h;nlinarith
  have L := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_id)
  filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop h₀).comp L).eventually_ge_atTop R,
    L.eventually_ge_atTop 1,((tendsto_rpow_atTop (show 0 < a*ν-1 by linarith)).comp L).eventually_ge_atTop (2*m)]
    with s hs hr hx hy
  simp only [Function.comp_apply,id_eq] at hr hx hy
  refine ⟨hs,hr,fun r t => ?_⟩
  have x : 0 < Real.log (2+s) := by linarith
  have p : Real.log (2+s) ^ (a*ν-1) * Real.log (2+s) ≤ r^ν := by
    rw [←Real.rpow_add_one x.ne',sub_add_cancel,Real.rpow_mul x.le]
    exact Real.rpow_le_rpow (by positivity) t hν.le
  rw [Real.rpow_def_of_pos (show 0 < s by linarith),Real.exp_le_exp]
  linarith only [p,mul_le_mul_of_nonneg_right hy x.le,
    mul_le_mul_of_nonneg_right (Real.log_le_log (show 0 < s by linarith) (show s ≤ 2+s by linarith)) hm]

theorem series [FHGR.U.Item3] (C : ℝ) (hν : 0 < ν) (hρ : 1 < ρ)
    (ha : 1 < a*ν) (hm : 0 ≤ m) :
    ∀ᶠ s : ℝ in atTop, ∀ r, Real.log (2+s)^a ≤ r → ∀ n,
      (∑ k ∈ Finset.range n, payment C ν (r*ρ^k)) ≤ s^(-m)/3 := by
  obtain ⟨x,hx,u⟩ := stage_term (C:=C) hν
  let G := (1-ρ⁻¹)⁻¹
  have ri : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have r0 : 0 < ρ⁻¹ := by positivity
  have g : 0 < G := inv_pos.mpr (by linarith)
  filter_upwards [rapid hν ha hm (max x (3*G))] with s h
  intro r hr n
  have t := h.2.1.trans hr
  have x1 := (le_max_left _ _).trans t
  have g1 := (le_max_right _ _).trans t
  have z : 0 < r := by linarith
  have p : 0 < s := by linarith [h.1]
  have term : ∀ k ∈ Finset.range n, payment C ν (r*ρ^k) ≤ s^(-m)*r⁻¹*(ρ⁻¹)^k := by
    intro k _
    have e : r ≤ r*ρ^k := le_mul_of_one_le_right z.le (one_le_pow₀ hρ.le)
    refine (u _ (x1.trans e)).trans ?_
    rw [mul_inv,←inv_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.2.2 _ (hr.trans e)) (by positivity)
  have geo : ∑ k ∈ Finset.range n, ρ⁻¹ ^ k ≤ G := by
    rw [show G = _ from (tsum_geometric_of_lt_one r0.le ri).symm]
    exact (summable_geometric_of_lt_one r0.le ri).sum_le_tsum _ fun _ _ => by positivity
  refine (Finset.sum_le_sum term).trans ?_
  rw [←Finset.mul_sum,mul_assoc,←mul_one_div]
  exact mul_le_mul_of_nonneg_left (by rw [inv_mul_eq_div,div_le_div_iff₀ z (by norm_num)];linarith) (by positivity)

#print axioms series
end FH.C13
