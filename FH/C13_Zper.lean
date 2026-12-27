/-
Torus partition comparison by summing the positive pointwise inequalities.
-/
import FH.C13_Activity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC
variable {L Ml : List Ev}

open FH.R4
variable {P : Params} {r g h : ℝ} {β : Fin 3 → ℝ}

theorem tor_weight (P : Params) (y : FHG.Fld)
    (r0 : 0 ≤ r) (hr : r * Real.exp 1 ≤ g)
    (h : Delta (d:ℝ)⁻¹ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (hε : ε ≤ 1/2) (hd : 2 ≤ d) (hp : ∀ x, w (redT d x) = w x)
    (ht : ts ∈ simplex (tbox d d) n) (ev : Fin n → FreeEvent) :
    FHG.weightT P r y Φ (FH.P.TH d d w ts ev) ≤
      FHG.er (Real.exp (240001*(d:ℝ)^2)) * FHG.weightT P g y Ψ (FH.P.TH d d w ts ev) := by
  have pos : 0 < d := by omega
  have rng : ∀ i, 0 < ts i ∧ ts i < d := fun i => by
    simpa [tbox,Box.t1,pos] using ht.2 i
  by_cases C : (∀ i, okT d (ev i)) ∧ ∃ v, run (FH.P.TH d d w ts ev).acts w = some v ∧
    ∀ x ∈ (tbox d 1).sites, v x = w x
  · have D : Dt d d w ts ev := by
      have b := C.2
      rw [acts_bT _ ht.1,run_bT pos] at b
      exact ⟨ht.1,rng,C.1,hp,b⟩
    have x := (abs_le.mp (comparison_torus h p q hε hd D)).2
    refine (le_of_eq (if_pos C)).trans ?_
    refine le_trans ?_ (le_of_eq (congrArg (fun k : ℝ≥0∞ => FHG.er (Real.exp (240001*(d:ℝ)^2)) * k) (if_pos C)).symm)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (paid P r0 hr _ _ _ _ ts ev x) (zero_le _)
  refine (le_of_eq (if_neg C)).trans (zero_le _)

theorem tor_z (P : Params) (y : FHG.Fld)
    (r0 : 0 ≤ r) (hr : r * Real.exp 1 ≤ g)
    (h : Delta (d:ℝ)⁻¹ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (hε : ε ≤ 1/2) (hd : 2 ≤ d) :
    FHG.Zper P r y Φ d d ≤
      FHG.er (Real.exp (240001*(d:ℝ)^2)) * FHG.Zper P g y Ψ d d := by
  obtain ⟨_,hp⟩ := perW_refl (d:=d) (by omega) true
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero];exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  unfold FHG.Zper FHG.ZT
  rw [c0,pow_zero,pow_zero,mul_left_comm _ (FHG.er (1 * _))]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' (FH.DR.simplex_meas _ _)).2
    (Filter.Eventually.of_forall (fun ts ht => ?_)))
  simp only [mul_one]
  exact tor_weight P y r0 hr h p q hε hd (hp w).2 ht ev

#print axioms tor_z
end FH.C13
