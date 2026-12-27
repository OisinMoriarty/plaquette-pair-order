/-
The single-field graded estimate for arbitrary aspect ratios. It uses
only the small-block bound and the pressure estimate on exact dyadic cubes.
-/
import FH.F8_Grade
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

def Leaves (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (j : ℕ) (m C σ : ℝ) :=
  ∀ i ≤ j, ∀ V : Box, Block V (mesh i) →
    (i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) →
      SS P g b Φ V ≤ er (Real.exp (dens m C σ (mesh i) * V.vol))

variable {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : FHG.MPot} {j : ℕ} {m C σ : ℝ}

theorem Leaves.bound (h : Data P g b Φ) (s : 0 < σ) (c : 0 ≤ C) (f : Leaves P g b Φ j m C σ) :
    Cond P g b Φ (mesh j) (dens m C σ (mesh j)) (remC σ C (seam P.τ) * (mesh j:ℝ)^σ) := by
  have τ := P.hτ
  have k : 0 ≤ seam P.τ := by unfold seam;positivity
  have r := remC_nn s c k
  have at_leaf (i : ℕ) (hi : i ≤ j) (V : Box) (v : Block V (mesh i))
      (e : i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) :
      SS P g b Φ V ≤ er (Real.exp (dens m C σ (mesh i) * V.vol +
        remC σ C (seam P.τ) * (mesh i:ℝ)^σ * score V (mesh i))) := by
    refine (f i hi V v e).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (by positivity) (score_nn _ _)))
  have recB : ∀ n ≤ j, Cond P g b Φ (mesh n) (dens m C σ (mesh n)) (remC σ C (seam P.τ) * (mesh n:ℝ)^σ) := by
    intro n
    induction n with
    | zero => exact fun h0 V v => at_leaf 0 h0 V v (Or.inl rfl)
    | succ n ih =>
      intro hj V v
      have p := mesh_one n
      have p' := mesh_one (n+1)
      rcases score_alt (mesh_dvd (n+1)) (by linarith) v with a|a
      · exact at_leaf (n+1) hj V v (Or.inr a)
      have eq : (mesh (n+1):ℝ) = 2*(mesh n:ℝ) := by rw [mesh_succ];push_cast;rfl
      have lg : Large V (mesh n) := by
        obtain ⟨a1,a2,a3⟩ := v.lg
        rw [eq] at a1 a2 a3
        exact ⟨by linarith,by linarith,by linarith⟩
      unfold SS
      refine iSup_le fun lam => iSup_le fun hw => ?_
      refine (cut_mesh h p lg (by positivity : 0 ≤ remC σ C (seam P.τ) * (mesh n:ℝ)^σ)
        (ih (by omega)) hw (e:=.open_) trivial).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      rw [eq] at a ⊢
      exact step_num s c k p (volume_nn V) a
  exact recB j le_rfl

theorem dyadic (h : Data P g b Φ) (s : 0 < σ) (c : 0 ≤ C) (f : Leaves P g b Φ j m C σ)
    {Q : Box} (q : Large Q (mesh j)) {lam : Record} (hw : FHG.Unrestr Q lam)
    {e : FHG.ExtM} (he : FHGR.U.ExtOk e Q lam) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp (dens m (plainC σ C (seam P.τ)) σ (mesh j) * Q.vol)) := by
  have τ := P.hτ
  have k : 0 ≤ seam P.τ := by unfold seam;positivity
  have r := remC_nn s c k
  have p := mesh_one j
  refine (cut_mesh h p q (by positivity : 0 ≤ remC σ C (seam P.τ) * (mesh j:ℝ)^σ)
    (Leaves.bound h s c f) hw he).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  exact last_num s c k p (volume_nn _) (score_le (by linarith) q)

end FH.F8
#print axioms FH.F8.dyadic
