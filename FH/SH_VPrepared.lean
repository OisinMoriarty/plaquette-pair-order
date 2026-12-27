/-
  Finite laminates priced against the initial field with a uniform bound on every chosen contact slope.
-/
import FH.SH_VMajor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {c C B ρ : ℝ} {J : V → V} {l : FluxSys_D}

theorem prepare (h : FHE.E1 q c C) (hj : L2v Q J) (hn : IsNormal J l)
    (hb : 0 ≤ B) (hρ : 0 < ρ) :
    ∃ M > 0, Nonempty (Slope q M) ∧ ∀ A : ℝ, 0 ≤ A →
      Prepared l q M A B ((∫ x in Q, FHE.conj q (J x)) + ρ) := by
  obtain ⟨ε,hε,he⟩ := allowance hρ (show 0 ≤ 4*B by positivity)
  obtain ⟨Y,hy,ey,M,hm,hy'⟩ := dense hj hε
  refine ⟨radius c C M, lt_of_lt_of_le zero_lt_one (radius_ge h hm), slope_ne h hm,fun A ha => ?_⟩
  let τ := ρ/16
  have ht : 0 < τ := by unfold τ; positivity
  let P := penalty A B (M/c) τ
  have hp : 0 ≤ P := (by positivity : 0 ≤ 2*B).trans (penalty_ge ha ht)
  obtain ⟨δ,hδ,hg'⟩ := allowance hρ (show 0 ≤ 4*P by positivity)
  obtain ⟨G,hg,eg,-⟩ := dense hj hδ
  obtain ⟨η,hη,he'⟩ := allowance hρ (show 0 ≤ expense B c C M from loss_nn hb _ _ _)
  obtain ⟨n,⟨N,hN,e,he'',hr⟩,ht'⟩ := ((rooms h hm hη).and
    (uni_close hg (show 0 < Real.sqrt (δ/3) by positivity))).exists
  let v : Cx n → V := fun k => G (corner (block k))
  obtain ⟨hi,hc⟩ := major_int h hj hy hg P B τ δ
  have hclose : ∀ k x, x ∈ dyCube (block k) → FHE.sq (G x - v k) ≤ δ := by
    intro k x hx
    have hv := ht' k _ (dy_whole (corner_mem (block k))) x (dy_whole hx)
    refine (vcoord (x := G x - v k) hv).trans ?_
    rw [Real.sq_sqrt (by positivity : 0 ≤ δ/3)]
    linarith
  refine (assemble h ha hb ht hj hn hy' hN v e he'' hr _ hi (fun k x hx =>
    major_ge ha hb ht J Y G x (hclose k x hx))).mono ?_
  rw [hc]
  have gy := (mul_le_mul_of_nonneg_left ey (by positivity : 0 ≤ 4*B)).trans he
  have gg := mul_le_mul_of_nonneg_left eg hp
  unfold τ
  linarith only [gy,gg,hg',hρ,he']

#print axioms prepare
end FH.QG.SH.VF
