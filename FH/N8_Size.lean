/-
FH.N8_Size. Bounds at the mesh and parent scales in F.6.
-/
import FH.N8_Mesh
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.F8
variable {c : Case} {F : FHG.Fix3} {Q : Box}

lemma volume_cube (q : Q.IsCube) (d : 256 ≤ Q.s) : Q.vol ≤ 3 * Q.s ^ 3 := by
  obtain ⟨_,w,e⟩ := cube_L q d
  have a : 0 ≤ Q.s := by linarith
  rw [Box.vol, ← e, q.2.2.2]
  have b : (Q.L1:ℝ) * (Q.L1:ℝ) ≤ 3 * Q.s^2 :=
    by nlinarith [sq_nonneg Q.s, pow_le_pow_left₀ (Nat.cast_nonneg Q.L1) w 2]
  exact (mul_le_mul_of_nonneg_right b a).trans_eq (by ring)

lemma large_mesh {u : ℝ} (hu : 4*u ≤ Q.s) (q : Q.IsCube) (d : 256 ≤ Q.s) :
    Large Q u := by
  obtain ⟨l,_,e⟩ := cube_L q d
  exact ⟨by linarith, by rw [← e];linarith, by rw [q.2.2.2];linarith⟩

lemma first_level (hF : F.Ok) (i : ℕ) : ∀ᶠ D : ℝ in atTop,
    256 ≤ D ∧ 4*(mesh i : ℝ) ≤ D ∧
      ∀ c : Case, c.D = D → SameP F.X.P₀ c.P →
        c.a ≤ (mesh i:ℝ) ^ (-(F.X.P₀.γ+F.X.P₀.δ)) := by
  have t : 0 < F.X.P₀.θ₁ := by linarith [hF.x.g11.1,hF.x.g11.2.2.2.2.1]
  have p : 0 < (mesh i : ℝ) := one_pos.trans_le (mesh_one _)
  have z := (tendsto_rpow_neg_atTop t).eventually (gt_mem_nhds
    (Real.rpow_pos_of_pos p (-(F.X.P₀.γ+F.X.P₀.δ))))
  filter_upwards [eventually_ge_atTop (256:ℝ),eventually_ge_atTop (4*(mesh i:ℝ)),z] with D h l a
  refine ⟨h,l,fun c hc s => ?_⟩
  unfold Case.a
  rw [hc]
  refine (amp_le c.P c.H D).trans ?_
  rw [s.2.1,s.2.2.2.2.1]
  exact max_le ((Real.rpow_le_rpow_of_exponent_le (show 1 ≤ D by linarith)
    (neg_le_neg hF.x.g12.2.2.le)).trans a.le) a.le

lemma power_budget (hF : F.Ok) (same : SameP F.X.P₀ c.P) (d : 1 ≤ c.D) :
    c.D^F.σ / c.D ≤ c.a^2 := by
  have p : 0 < c.D := by linarith
  rw [← wt p]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ c.D ^ (-c.P.γ))
    (show c.D ^ (-c.P.γ) ≤ c.a from le_max_left _ _) 2)
  rw [same.2.1, ← Real.rpow_mul_natCast p.le]
  refine Real.rpow_le_rpow_of_exponent_le d ?_
  unfold FHG.Fix3.σ
  push_cast
  linarith [hF.x.g11.2.1, hF.x.g11.1]

lemma terminal_budget (hF : F.Ok) (same : SameP F.X.P₀ c.P) (d : 256 ≤ c.D)
    (q : Q.IsCube) (sd : Q.s = c.D)
    {B E : ℝ} (hb : 0 ≤ B) (he : 0 ≤ E) {b : Fin 3 → ℝ} (l : FHG.n3 b ≤ c.a) :
    dens (FH.F8.main c.P B b) E F.σ c.D * Q.vol ≤ c.P.p * Q.vol + 3 * (B+E) * c.T := by
  have v : Q.vol ≤ 3 * c.D^3 := by rw [← sd] at d ⊢; exact volume_cube q d
  have n : 0 ≤ FHG.n3 b := Real.sqrt_nonneg _
  have cost := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n l 2) hb)
    (mul_le_mul_of_nonneg_left (power_budget hF same (by linarith)) he)
  have bd := mul_le_mul cost v (volume_nn _) (by positivity)
  unfold dens FH.F8.main Case.T TT
  unfold Case.a at bd
  linarith only [bd]

#print axioms terminal_budget
end FH.N8
