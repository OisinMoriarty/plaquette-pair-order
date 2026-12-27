import FH.G22_Zone
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

structure Nice (b : Vec → Vec) (K : ℝ) : Prop where
  cont : Continuous b
  pos : 0 < K
  size : ∀ x ∈ zone, ∀ o, |b x o| ≤ K
  lip : ∀ x ∈ zone, ∀ y ∈ zone, ∀ o, |b x o - b y o| ≤ K * dist x y

theorem gradient_nice {ψ : Vec → ℝ} (s : FHE.Smooth ψ) :
    ∃ K, Nice (FHE.grad ψ) K := by
  let b := FHE.grad ψ
  have u : ContDiff ℝ 1 b := contDiff_pi.mpr (fun _ =>
    (s.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))).clm_apply contDiff_const)
  obtain ⟨M,d⟩ := zone_compact.exists_bound_of_continuousOn
    (u.continuous_fderiv le_rfl).continuousOn
  have p : LipschitzOnWith (Real.toNNReal M) b zone := by
    refine (convex_Icc (0:Vec) 1).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (u.differentiable le_rfl) x) fun x hx => ?_
    rw [←NNReal.coe_le_coe,coe_nnnorm]
    exact (d x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨C,g,e⟩ := bound u.continuous
  refine ⟨max C (Real.toNNReal M : ℝ),u.continuous,lt_max_of_lt_left g,
    fun x hx o => (e x hx o).trans (le_max_left ..),?_⟩
  intro x hx y hy o
  have h := p.dist_le_mul x hx y hy
  rw [dist_eq_norm] at h
  rw [←Real.norm_eq_abs]
  exact (norm_le_pi_norm (b x - b y) o).trans
    (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

#print axioms gradient_nice
end FH.G22
