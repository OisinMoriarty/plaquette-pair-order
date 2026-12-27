/-
  The residual-strip induction of F8 with graph pressure, flags and additive tilts at every level.
-/
import FH.SH_PInput
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
variable {m C σ : ℝ} {j : ℕ}

def Leaves (rk : RankRule) (c : Case) (G : Graph) (F : Tilt G) (j : ℕ) (m C σ : ℝ) :=
  ∀ i ≤ j, ∀ V : Box, Block V (mesh i) →
    (i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) →
    Bound rk c G F V (mesh i) (dens m C σ (mesh i) * V.vol)

theorem panel_linear (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hu : 1 ≤ (u:ℝ)) (hq : Large Q u) (hs : (u:ℝ) ≤ s)
    {x y : ℝ} (hy : 0 ≤ y) (h : ∀ V : Box, Block V u → Bound rk c G F V u
      (x*V.vol + y*score V u)) :
    Bound rk c G F Q s (toll c.P * (Q.vol/u) + (x*Q.vol + y*score Q (2*(u:ℝ)))) := by
  obtain ⟨p⟩ := panel hu hq
  refine (p.bound hc hF hmF hu hs (x:=fun i => x*(p.B i).vol + y*score (p.B i) u)
    (fun i hi => h _ (p.block i hi))).mono ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.dv.vol]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left p.rem hy))

theorem Leaves.graded (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hl : Leaves rk c G F j m C σ) :
    ∀ V : Box, Block V (mesh j) → Bound rk c G F V (mesh j)
      (dens m C σ (mesh j) * V.vol + remC σ C (toll c.P) * (mesh j:ℝ)^σ * score V (mesh j)) := by
  have k := toll_nn c.P
  have r := remC_nn hσ hC k
  have at_leaf (i : ℕ) (hi : i ≤ j) (V : Box) (v : Block V (mesh i))
      (e : i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) :
      Bound rk c G F V (mesh i) (dens m C σ (mesh i)*V.vol +
        remC σ C (toll c.P) * (mesh i:ℝ)^σ * score V (mesh i)) :=
    (hl i hi V v e).mono (le_add_of_nonneg_right (mul_nonneg (by positivity) (score_nn _ _)))
  have recB : ∀ n ≤ j, ∀ V : Box, Block V (mesh n) → Bound rk c G F V (mesh n)
      (dens m C σ (mesh n) * V.vol + remC σ C (toll c.P) * (mesh n:ℝ)^σ * score V (mesh n)) := by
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
      refine (panel_linear hc hF hmF p lg (show (mesh n:ℝ) ≤ mesh (n+1) by linarith)
        (by positivity : 0 ≤ remC σ C (toll c.P) * (mesh n:ℝ)^σ)
        (ih (by omega))).mono ?_
      rw [eq] at a ⊢
      exact step_num hσ hC k p (volume_nn V) a
  exact recB j le_rfl

theorem Leaves.dyadic (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hl : Leaves rk c G F j m C σ)
    (hq : Large Q (mesh j)) (hs : (mesh j:ℝ) ≤ s) :
    Bound rk c G F Q s (dens m (plainC σ C (toll c.P)) σ (mesh j) * Q.vol) := by
  have k := toll_nn c.P
  have r := remC_nn hσ hC k
  have p := mesh_one j
  refine (panel_linear hc hF hmF p hq hs
    (by positivity : 0 ≤ remC σ C (toll c.P) * (mesh j:ℝ)^σ)
    (hl.graded hc hF hmF hσ hC)).mono ?_
  exact last_num hσ hC k p (volume_nn _) (score_le (by linarith) hq)

#print axioms Leaves.dyadic
end FH.QG.SH.MF
