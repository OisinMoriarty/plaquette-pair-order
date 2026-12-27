/-
FH.ER_Tile: dyadic squares of `E_Defs`: measurability, area, partition of the unit square, children; Cauchy's inequality for `[0,∞]` integrals.
-/
import FH.E_Conv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-- half-open unit square -/
def sq01 : Set P2 := {y | ∀ i, 0 ≤ y i ∧ y i < 1}
/-- index of the square of level `j` that contains `p` -/
def idx (j : ℕ) (p : P2) (h : p ∈ sq01) : Fin 2 → Fin (2 ^ j) := fun i => ⟨⌊(2:ℝ) ^ j * p i⌋₊, by
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  rw [Nat.floor_lt (mul_nonneg h2.le (h i).1)]; push_cast
  calc (2:ℝ) ^ j * p i < 2 ^ j * 1 := mul_lt_mul_of_pos_left (h i).2 h2
    _ = _ := mul_one _⟩
theorem tile_sub {j : ℕ} (P : Dy j) : tile P ⊆ sq01 := by
  intro p hp i
  obtain ⟨h1, h2⟩ := hp i
  have h3 : (0:ℝ) < 2 ^ j := by positivity
  refine ⟨(by positivity : (0:ℝ) ≤ ((P.2 i : ℕ) : ℝ) / 2 ^ j).trans h1, h2.trans_le ?_⟩
  rw [div_le_one h3]
  have : (P.2 i : ℕ) + 1 ≤ 2 ^ j := (P.2 i).2
  exact_mod_cast this
theorem mem_tile {j : ℕ} {P : Dy j} {p : P2} (h : p ∈ sq01) : p ∈ tile P ↔ P.2 = idx j p h := by
  have h3 : (0:ℝ) < 2 ^ j := by positivity
  have key : ∀ i, (((P.2 i : ℕ) : ℝ) / 2 ^ j ≤ p i ∧ p i < (((P.2 i : ℕ) : ℝ) + 1) / 2 ^ j) ↔ P.2 i = idx j p h i := by
    intro i
    rw [Fin.ext_iff, div_le_iff₀ h3, lt_div_iff₀ h3, mul_comm (p i)]
    have := Nat.floor_eq_iff (mul_nonneg h3.le (h i).1) (n := (P.2 i : ℕ))
    exact ⟨fun h' => (this.2 h').symm, fun h' => this.1 h'.symm⟩
  constructor
  · intro hp; funext i; exact (key i).1 (hp i)
  · intro hp i; exact (key i).2 (congrFun hp i)
theorem meas_tile {j : ℕ} (P : Dy j) : MeasurableSet (tile P) := by
  unfold tile; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
theorem meas_sq01 : MeasurableSet sq01 := by
  unfold sq01; simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
theorem vol_tile {j : ℕ} (P : Dy j) : volume (tile P) = er ((4:ℝ) ^ j)⁻¹ := by
  have h : tile P = Set.univ.pi fun i : Fin 2 => Set.Ico (((P.2 i : ℕ) : ℝ) / 2 ^ j) ((((P.2 i : ℕ) : ℝ) + 1) / 2 ^ j) := by
    ext x; simp [tile, Set.mem_pi]
  have h3 : (0:ℝ) < 2 ^ j := by positivity
  have e : ∀ i, (((P.2 i : ℕ) : ℝ) + 1) / 2 ^ j - ((P.2 i : ℕ) : ℝ) / 2 ^ j = (2 ^ j)⁻¹ := fun i => by field_simp; ring
  rw [h, volume_pi_pi]
  simp only [Real.volume_Ico, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold er
  rw [← ENNReal.ofReal_pow (by positivity)]; congr 1
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← inv_pow, ← inv_pow, ← pow_mul]; congr 1; ring
theorem tile_disj {j : ℕ} {a a' : Face} {k k' : Fin 2 → Fin (2 ^ j)} (h : k ≠ k') : Disjoint (tile (a, k)) (tile (a', k')) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have hp := tile_sub _ h1
  exact h (((mem_tile hp).1 h1).trans ((mem_tile hp).1 h2).symm)
theorem tile_cover (j : ℕ) (a : Face) : ⋃ k, tile ((a, k) : Dy j) = sq01 := by
  ext p; constructor
  · intro h; obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h; exact tile_sub _ hk
  · intro h; exact Set.mem_iUnion.2 ⟨idx j p h, (mem_tile h).2 rfl⟩
/-- a measure of the unit square is the sum over the squares of one level -/
theorem sum_tile (μ : Measure P2) (j : ℕ) (a : Face) : ∑ k, μ (tile ((a, k) : Dy j)) = μ sq01 := by
  rw [← tile_cover j a, measure_iUnion (fun k k' h => tile_disj h) fun k => meas_tile _, tsum_fintype]
theorem sum_lint (μ : Measure P2) (f : P2 → ℝ≥0∞) (j : ℕ) (a : Face) : ∑ k, ∫⁻ p in tile ((a, k) : Dy j), f p ∂μ = ∫⁻ p in sq01, f p ∂μ := by
  rw [← tile_cover j a, lintegral_iUnion (fun k => meas_tile _) (fun k k' h => tile_disj h), tsum_fintype]
/-- the children of a square: indices -/
theorem par_idx {j : ℕ} {p : P2} (h : p ∈ sq01) (a : Face) : par ((a, idx (j + 1) p h) : Dy (j + 1)) = (a, idx j p h) := by
  refine Prod.ext rfl (funext fun i => Fin.ext ?_)
  change ⌊(2:ℝ) ^ (j + 1) * p i⌋₊ / 2 = ⌊(2:ℝ) ^ j * p i⌋₊
  have hx : 0 ≤ (2:ℝ) ^ j * p i := mul_nonneg (by positivity) (h i).1
  have e : (2:ℝ) ^ (j + 1) * p i = 2 * ((2:ℝ) ^ j * p i) := by rw [pow_succ]; ring
  rw [e]
  set x := (2:ℝ) ^ j * p i
  have h1 := Nat.floor_le (mul_nonneg two_pos.le hx)
  have h2 := Nat.lt_floor_add_one (2 * x)
  set n := ⌊2 * x⌋₊
  symm
  rw [Nat.floor_eq_iff hx]
  have h3 : (n:ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod n 2).symm
  have h4 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt n two_pos)
  have h5 : (0:ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith
theorem mem_child {j : ℕ} {P' : Dy (j + 1)} {p : P2} (h : p ∈ tile P') : p ∈ tile (par P') := by
  have hp := tile_sub _ h
  rw [mem_tile hp]
  have h1 := (mem_tile hp).1 h
  have h2 : P' = (P'.1, idx (j + 1) p hp) := Prod.ext rfl h1
  rw [h2, par_idx]
theorem tile_children {j : ℕ} (P : Dy j) : tile P = ⋃ P' : {P' : Dy (j + 1) // par P' = P}, tile P'.1 := by
  ext p; constructor
  · intro h
    have hp := tile_sub _ h
    refine Set.mem_iUnion.2 ⟨⟨(P.1, idx (j + 1) p hp), ?_⟩, (mem_tile hp).2 rfl⟩
    rw [par_idx]; exact Prod.ext rfl ((mem_tile hp).1 h).symm
  · intro h; obtain ⟨⟨P', h1⟩, h2⟩ := Set.mem_iUnion.1 h
    rw [← h1]; exact mem_child h2
theorem children_disj {j : ℕ} (P : Dy j) : Pairwise fun P' P'' : {P' : Dy (j + 1) // par P' = P} => Disjoint (tile P'.1) (tile P''.1) := by
  rintro ⟨⟨a, k⟩, h1⟩ ⟨⟨a', k'⟩, h2⟩ hne
  refine tile_disj fun hk => hne ?_
  have : a = a' := by
    have e1 : a = P.1 := congrArg Prod.fst h1
    have e2 : a' = P.1 := congrArg Prod.fst h2
    exact e1.trans e2.symm
  subst this; subst hk; rfl
theorem meas_children (μ : Measure P2) {j : ℕ} (P : Dy j) : μ (tile P) = ∑ P' : Dy (j + 1), if par P' = P then μ (tile P') else 0 := by
  classical
  rw [tile_children P, measure_iUnion (children_disj P) fun P' => meas_tile _, tsum_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun P' : Dy (j + 1) => par P' = P) (fun x => by simp) fun P' => μ (tile P')).symm

/-- `(∫_A f)² ≤ |A| ∫_A f²`, with no integrability assumption -/
theorem cauchy_er {α : Type} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ} (hf : AEMeasurable f μ) : er ((∫ x, f x ∂μ) ^ 2) ≤ μ Set.univ * ∫⁻ x, er (f x ^ 2) ∂μ := by
  have h1 : er |∫ x, f x ∂μ| ≤ ∫⁻ x, er |f x| ∂μ := by
    by_cases h : Integrable f μ
    · refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans (le_of_eq ?_)
      exact ofReal_integral_eq_lintegral_ofReal h.abs (Eventually.of_forall fun _ => abs_nonneg _)
    · rw [integral_undef h]; simp [er]
  have h2 : ∫⁻ x, er |f x| ∂μ ≤ (μ Set.univ) ^ (1/2:ℝ) * (∫⁻ x, er (f x ^ 2) ∂μ) ^ (1/2:ℝ) := by
    have hm : AEMeasurable (fun x => er |f x|) μ := ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hf)
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) (f := fun _ => 1) (g := fun x => er |f x|) aemeasurable_const hm
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    refine lintegral_congr fun x => ?_
    unfold er
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]; congr 1
    rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  have h3 : er ((∫ x, f x ∂μ) ^ 2) = (er |∫ x, f x ∂μ|) ^ 2 := by unfold er; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h3]
  refine (pow_le_pow_left' (h1.trans h2) 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
end FHE
