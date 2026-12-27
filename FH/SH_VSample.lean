/-
  Uniform convergence of the smooth face averages to the values
  throughout the adjacent cell.
-/
import FH.SH_VSmooth
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def whole (n : ℕ) (k : Cx n) : Set V := {x | ∀ i,
  ((k i : ℕ):ℝ) / 2^n ≤ x i ∧ x i ≤ (((k i : ℕ) : ℝ)+1) / 2^n}

theorem whole_of_in {n : ℕ} {k : Cx n} {x} (hx : x ∈ cell n k) :
    x ∈ whole n k := fun i => ⟨(hx i).1.le,(hx i).2.le⟩

theorem whole_sub {n : ℕ} (k : Cx n) : whole n k ⊆ Set.Icc (0:V) 1 := by
  intro x hx
  refine ⟨fun i => (le_trans ?_ (hx i).1),fun i => le_trans (hx i).2 ?_⟩
  · change 0 ≤ _
    positivity
  · change _ ≤ (1:ℝ)
    rw [div_le_one (by positivity)]
    exact_mod_cast (k i).2

theorem whole_diam {n : ℕ} {k : Cx n} {x y} (hx : x ∈ whole n k) (hy : y ∈ whole n k) :
    dist x y ≤ ((2:ℝ)^n)⁻¹ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ ((2:ℝ)^n)⁻¹)).2 fun i => ?_
  have a := hx i
  have b := hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le,inv_eq_one_div]
  rw [add_div] at a b
  constructor <;> linarith

theorem uni_close {W : V → V} (h : Continuous W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ k : Cx n, ∀ x ∈ whole n k, ∀ y ∈ whole n k, ∀ i, |W y i - W x i| ≤ δ := by
  obtain ⟨η,hη,hc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (h.continuousOn : ContinuousOn W (Set.Icc (0:V) 1))) δ hδ
  have hlim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
  filter_upwards [hlim.eventually_lt_const hη] with n hn
  intro k x hx y hy i
  have e := hc y (whole_sub k hy) x (whole_sub k hx) ((whole_diam hy hx).trans_lt hn)
  rw [dist_eq_norm] at e
  exact (norm_le_pi_norm (W y-W x) i).trans e.le

theorem sample_slice {n : ℕ} {U : V → V} (h : Continuous U) {k : Cx n} (i : Fin 3)
    {t : ℝ} (ht : ((k i : ℕ):ℝ) / 2^n ≤ t) (ht' : t ≤ (((k i : ℕ) : ℝ)+1) / 2^n)
    {c δ : ℝ} (hc : ∀ y ∈ whole n k, |U y i - c| ≤ δ) :
    |4^n * fi (fun x => U x i) n i t (fun j => k (i.succAbove j)) - c| ≤ δ := by
  let P : Dy n := ((i,false), fun j => k (i.succAbove j))
  let f : P2 → ℝ := fun p => U (Fin.insertNth (α := fun _ => ℝ) i t p) i
  have cf : Continuous f :=
    (continuous_apply i).comp (h.comp ((ins_c i).comp (continuous_const.prodMk continuous_id)))
  have hp : ∀ p ∈ tile P, |f p - c| ≤ δ := by
    intro p hP
    refine hc _ (fun j => ?_)
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j,rfl⟩
    · rw [Fin.insertNth_apply_same]
      exact ⟨ht,ht'⟩
    · rw [Fin.insertNth_apply_succAbove]
      exact ⟨(hP j).1,(hP j).2.le⟩
  have hv : volume (tile P) < ⊤ := by rw [vol_tile]; exact ENNReal.ofReal_lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun p => f p - c) (C := δ) hv hp
  have hi : IntegrableOn f (tile P) := int_ti cf n (fun j => k (i.succAbove j))
  rw [integral_sub hi (integrableOn_const hv.ne), setIntegral_const, vol_real, smul_eq_mul, Real.norm_eq_abs] at h1
  have h4 : (0:ℝ) < 4 ^ n := by positivity
  change |4^n * (∫ p in tile P, f p) - c| ≤ δ
  rw [show 4^n * (∫ p in tile P, f p) - c = 4^n * ((∫ p in tile P, f p) - (4^n)⁻¹ * c) by field_simp,
    abs_mul,abs_of_pos h4]
  calc _ ≤ 4^n * (δ * (4^n)⁻¹) := by gcongr
    _ = δ := by field_simp

theorem sample_close {W : V → V} (h : Continuous W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ k : Cx n, ∀ x ∈ cell n k, ∀ i, |RT n (sample n W) x i - W x i| ≤ δ := by
  filter_upwards [uni_close h hδ] with n hn
  intro k x hx i
  have a := hn k x (whole_of_in hx)
  obtain ⟨t,ht,ht',e⟩ := RT_in (φ := sample n W) hx i
  have hi := (whole_of_in hx i).1.trans (whole_of_in hx i).2
  have y1 := abs_le.1 (sample_slice h i le_rfl hi (fun _ hy => a _ hy i))
  have y2 := abs_le.1 (sample_slice h i hi le_rfl (fun _ hy => a _ hy i))
  have hu : (fun j : Fin 2 => up (fun j => (k j:ℕ)) i (i.succAbove j)) =
      fun j => (k (i.succAbove j):ℕ) := funext fun j => up_ne _ (Fin.succAbove_ne i j)
  rw [e,abs_le]
  unfold sample
  rw [hu,up_self,Nat.cast_add,Nat.cast_one]
  constructor <;> nlinarith

#print axioms sample_close
end FH.QG.SH.VF
