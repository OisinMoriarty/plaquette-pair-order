/-
FH.K_Net: the geometric clause of `D_10_13` (Lemma D.10.2: net of directions, hull of the velocities) is proved; what is left of `D_10_13` is `Rec_13`, the records of D.11/D.13.3 for given unit vectors and all large `M₀`.
No axioms, no `sorry`.
-/
import FH.DX_All
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
open Filter Topology
noncomputable section
namespace FH.K
open FH

theorem dot_le (a b : V3_D) : |dot3_D a b| ≤ Real.sqrt (V3_D.sq a) * Real.sqrt (V3_D.sq b) := by
  have na : 0 ≤ V3_D.sq a := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul na]
  refine Real.abs_le_sqrt ?_
  unfold dot3_D V3_D.sq; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
/-- a finite net on the unit sphere -/
theorem net {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) ∧ ∀ z : V3_D, V3_D.sq z = 1 → ∃ k, Real.sqrt (V3_D.sq (z - u k)) ≤ ε := by
  classical
  have cs : Continuous V3_D.sq := by unfold V3_D.sq; fun_prop
  set S : Set V3_D := {z | V3_D.sq z = 1} with hS
  have cp : IsCompact S := by
    refine (isCompact_Icc (a := (-1 : V3_D)) (b := 1)).of_isClosed_subset (isClosed_eq cs continuous_const) fun z hz => ?_
    have h : ∀ i, |z i| ≤ 1 := fun i => by
      rw [← sq_le_one_iff_abs_le_one]
      exact (Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_of_eq hz)
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  obtain ⟨t, ht, hc⟩ := cp.elim_nhds_subcover (fun u => {z | V3_D.sq (z - u) < ε ^ 2}) fun u _ =>
    (isOpen_lt (cs.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by simp [V3_D.sq]; positivity)
  refine ⟨t.card, fun k => (t.equivFin.symm k).1, fun k => ht _ (t.equivFin.symm k).2, fun z hz => ?_⟩
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 (hc hz)
  refine ⟨t.equivFin ⟨u, hu⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact Real.sqrt_le_iff.2 ⟨hε.le, (show V3_D.sq (z - u) < ε ^ 2 from h).le⟩
theorem clm_dot (f : V3_D →L[ℝ] ℝ) (x : V3_D) : f x = dot3_D (fun i => f (Pi.single i 1)) x := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]; unfold dot3_D
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : V3_D) = x i • (Pi.single i 1 : V3_D) := by
    ext k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [this, map_smul, smul_eq_mul, mul_comm]
/-- if every unit direction sees some `v k` at height `≥ H`, the hull contains the ball -/
theorem hull_ball {N : ℕ} {v : Fin N → V3_D} {H : ℝ} (hH : 0 < H) (h : ∀ z, V3_D.sq z = 1 → ∃ k, H ≤ dot3_D z (v k)) : {x : V3_D | V3_D.sq x ≤ H ^ 2} ⊆ convexHull ℝ (Set.range v) := by
  intro x hx
  by_contra hn
  obtain ⟨f, a, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) (Set.finite_range v).isClosed_convexHull hn
  set g : V3_D := fun i => f (Pi.single i 1) with hg
  have h2' : ∀ k, f x < f (v k) := fun k => h1.trans (h2 _ (subset_convexHull ℝ _ ⟨k, rfl⟩))
  have ng : 0 ≤ V3_D.sq g := Finset.sum_nonneg fun i _ => sq_nonneg _
  have gp : 0 < V3_D.sq g := by
    refine lt_of_le_of_ne ng fun e => ?_
    have z : ∀ i, g i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).1 e.symm i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    obtain ⟨k, -⟩ := h (Pi.single 0 1) (by simp [V3_D.sq, Fin.sum_univ_three])
    have := h2' k
    rw [clm_dot, clm_dot f (v k)] at this
    simp only [dot3_D] at this; simp only [hg] at z; simp [z] at this
  set r := Real.sqrt (V3_D.sq g) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 gp
  have r2 : r ^ 2 = V3_D.sq g := Real.sq_sqrt ng
  obtain ⟨k, hk⟩ := h (fun i => -(g i / r)) (by
    unfold V3_D.sq at r2 ⊢; rw [Fin.sum_univ_three] at r2 ⊢
    field_simp; linarith)
  have e : dot3_D (fun i => -(g i / r)) (v k) = -(f (v k) / r) := by
    rw [clm_dot f]; unfold dot3_D; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hg]; ring
  rw [e] at hk
  have c := dot_le g x
  rw [show dot3_D g x = f x from (clm_dot f x).symm] at c
  have sx : Real.sqrt (V3_D.sq x) ≤ H := Real.sqrt_le_iff.2 ⟨hH.le, hx⟩
  have c' : |f x| ≤ r * H := c.trans (mul_le_mul_of_nonneg_left sx r0.le)
  have a1 := (abs_le.1 c').1
  have a2 := h2' k
  have a3 : f (v k) / r ≤ -H := by linarith
  rw [div_le_iff₀ r0] at a3; linarith
/-- **the geometric part of D.10.2** -/
theorem net_hull {cp : ℝ} (hc : 0 < cp) (C' : ℝ) {H M₀ : ℝ} (hH : 0 < H) (hM : 0 < M₀) (h : 4 * H ≤ cp * M₀) : ∃ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) ∧
    ∀ v : Fin N → V3_D, (∀ k, cp * M₀ / 2 ≤ dot3_D (u k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ C' * M₀) → {x : V3_D | V3_D.sq x ≤ H ^ 2} ⊆ convexHull ℝ (Set.range v) := by
  set ε := cp / (4 * (|C'| + 1)) with hε
  have p : 0 < |C'| + 1 := by positivity
  have e0 : 0 < ε := by positivity
  obtain ⟨N, u, h1, h2⟩ := net e0
  refine ⟨N, u, h1, fun v hv => hull_ball hH fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := h2 z hz
  refine ⟨k, ?_⟩
  have a := dot_le (z - u k) (v k)
  have b : dot3_D (z - u k) (v k) = dot3_D z (v k) - dot3_D (u k) (v k) := by
    unfold dot3_D; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  have c : Real.sqrt (V3_D.sq (z - u k)) * Real.sqrt (V3_D.sq (v k)) ≤ ε * ((|C'| + 1) * M₀) :=
    mul_le_mul hk ((hv k).2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C']) hM.le)) (Real.sqrt_nonneg _) e0.le
  have d : ε * ((|C'| + 1) * M₀) = cp * M₀ / 4 := by rw [hε]; field_simp
  have a' := (abs_le.1 (a.trans c)).1
  rw [b, d] at a'
  linarith [(hv k).1]
/-- **what is left of `D_10_13`**: D.10.2 (probability), D.10.3, D.11, D.13.3 for given unit vectors: records exist; `c_per`, `C'` before `M₀` -/
def Rec_13 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : Prop :=
  ∃ cp > 0, ∃ C' M₁ : ℝ, ∀ M₀ ≥ M₁, 0 < M₀ → ∀ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) → D_13_3 A G14 P₀ c cp C' M₀ N u
theorem d1013_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} (h : Rec_13 A G14 P₀ c) : D_10_13 A G14 P₀ c := by
  obtain ⟨cp, hc, C', M₁, h⟩ := h
  refine ⟨cp, hc, C', fun H hH => ?_⟩
  have p : 0 < 4 * H / cp := by positivity
  have M0 : 0 < max M₁ (4 * H / cp) := lt_max_of_lt_right p
  obtain ⟨N, u, h1, h2⟩ := net_hull hc C' hH M0 (by have := le_max_right M₁ (4 * H / cp); rw [div_le_iff₀ hc] at this; linarith)
  exact ⟨_, M0, N, u, h2, h _ (le_max_left _ _) M0 N u h1⟩
#print axioms d1013_of
end FH.K
