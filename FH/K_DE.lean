/-
FH.K_DE: the piecewise constant field with the six given normal traces (Lemma D.15, first step). Two planes `x₁ = x₂`, `x₂ = x₃` are enough (the text takes a triangulation by tetrahedra).
Also: a point of the hull of `W ⊂ ℝ³` is in `Cm W 3` (Carathéodory). No axioms, no `sorry`.
-/
import FH.K_DD
import FH.K_Car
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Filter Topology
noncomputable section
namespace FH.K
open FH

/-! ## Carathéodory -/
theorem sub_Cm {W : Set V3_D} : ∀ m, W ⊆ Cm W m
  | 0 => le_rfl
  | m + 1 => fun w hw => ⟨1, zero_le_one, le_rfl, w, hw, w, sub_Cm m hw, by simp⟩
theorem wt_Cm {W : Set V3_D} : ∀ (m : ℕ) (t : Finset V3_D), t.card ≤ m + 1 → (∀ x ∈ t, x ∈ W) → ∀ a : V3_D → ℝ, (∀ x ∈ t, 0 ≤ a x) → ∑ x ∈ t, a x = 1 → ∑ x ∈ t, a x • x ∈ Cm W m := by
  classical
  intro m
  induction m with
  | zero =>
    intro t ht hW a _ h1
    rcases Finset.card_le_one_iff_subset_singleton.1 ht with ⟨x, hx⟩
    rcases Finset.subset_singleton_iff.1 hx with rfl | rfl
    · simp at h1
    · rw [Finset.sum_singleton] at h1 ⊢; rw [h1, one_smul]; exact hW _ (Finset.mem_singleton_self _)
  | succ m ih =>
    intro t ht hW a h0 h1
    have ne : t.Nonempty := by by_contra h; rw [Finset.not_nonempty_iff_eq_empty.1 h] at h1; simp at h1
    obtain ⟨x, hx⟩ := ne
    have e1 := Finset.add_sum_erase t a hx
    have e2 := Finset.add_sum_erase t (fun x => a x • x) hx
    have hs : ∀ y ∈ t.erase x, 0 ≤ a y := fun y hy => h0 y (Finset.mem_of_mem_erase hy)
    have s0 := Finset.sum_nonneg hs
    refine ⟨a x, h0 x hx, by linarith, x, hW x hx, ?_⟩
    rw [← e2]
    rcases eq_or_lt_of_le s0 with s | s
    · refine ⟨x, sub_Cm m (hW x hx), ?_⟩
      have z := (Finset.sum_eq_zero_iff_of_nonneg hs).1 s.symm
      rw [Finset.sum_eq_zero fun y hy => by rw [z y hy, zero_smul]]
      have ax : a x = 1 := by linarith
      simp [ax]
    · refine ⟨∑ y ∈ t.erase x, (a y / ∑ z ∈ t.erase x, a z) • y, ih _ (by rw [Finset.card_erase_of_mem hx]; omega) (fun y hy => hW y (Finset.mem_of_mem_erase hy)) _ (fun y hy => div_nonneg (hs y hy) s0)
        (by rw [← Finset.sum_div]; exact div_self s.ne'), ?_⟩
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, show 1 - a x = ∑ z ∈ t.erase x, a z by linarith, mul_div_cancel₀ _ s.ne']
theorem hull_Cm {W : Set V3_D} {v : V3_D} (h : v ∈ convexHull ℝ W) : v ∈ Cm W 3 := by
  classical
  rw [convexHull_eq_union] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨t, tW, ai, hv⟩ := h
  rw [Finset.mem_convexHull'] at hv
  obtain ⟨a, a0, a1, rfl⟩ := hv
  refine wt_Cm 3 t ?_ (fun x hx => tW hx) a a0 a1
  have ne : t.Nonempty := by by_contra h; rw [Finset.not_nonempty_iff_eq_empty.1 h] at a1; simp at a1
  obtain ⟨x, hx⟩ := ne
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨x, hx⟩ : t)).1 ai
  have c := li.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at c
  have : Fintype.card {y : t // y ≠ ⟨x, hx⟩} = t.card - 1 := by simp [Fintype.card_subtype_compl]
  omega

/-! ## Integrals over the faces -/
def Sq : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 1
def Fc (f : V3_D → ℝ) (i : Fin 3) (c : ℝ) : ℝ := ∫ y in Sq, f (i.insertNth c y)
theorem ins_cont2 (i : Fin 3) : Continuous fun p : ℝ × (Fin 2 → ℝ) => (i.insertNth p.1 p.2 : V3_D) := by
  refine continuous_pi fun k => ?_
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · simpa using continuous_fst
  · simpa using (continuous_apply k).comp continuous_snd
theorem Sq_int {F : (Fin 2 → ℝ) → ℝ} (h : Continuous F) : IntegrableOn F Sq := by
  have : IntegrableOn F (Set.Icc 0 1) := h.continuousOn.integrableOn_compact isCompact_Icc
  exact this.mono_set fun y hy => ⟨fun k => (hy k trivial).1.le, fun k => (hy k trivial).2.le⟩
theorem Sq_int' {F : (Fin 2 → ℝ) → ℝ} (h : Measurable F) {C : ℝ} (hC : ∀ y ∈ Sq, |F y| ≤ C) : IntegrableOn F Sq :=
  Measure.integrableOn_of_bounded (M := C) (ne_top_of_le_ne_top (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).measure_lt_top.ne (measure_mono fun y hy => ⟨fun k => (hy k trivial).1.le, fun k => (hy k trivial).2.le⟩)) h.aestronglyMeasurable
    ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).2 (Eventually.of_forall hC))
/-- the part of the cube below a graph over the face `x_i = 0` -/
def slabH (f : V3_D → ℝ) (i : Fin 3) (β : V3_D → ℝ) : V3_D → ℝ := cube.indicator fun x => if x i < β x then fderiv ℝ f x (E3 i) else 0
theorem cube_ms : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
theorem slab {f : V3_D → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) {β : V3_D → ℝ} (hβ : Measurable β) {γ : (Fin 2 → ℝ) → ℝ} (e : ∀ t y, β (i.insertNth t y) = γ y) (h01 : ∀ y ∈ Sq, 0 ≤ γ y ∧ γ y ≤ 1) :
    Integrable (slabH f i β) ∧ ∫ x, slabH f i β x = ∫ y in Sq, (f (i.insertNth (γ y) y) - f (i.insertNth 0 y)) := by
  have dg : Continuous fun x => fderiv ℝ f x (E3 i) := (hf.continuous_fderiv le_rfl).clm_apply continuous_const
  have I : Integrable (slabH f i β) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : V3_D)) (b := 1)).exists_bound_of_continuousOn dg.continuousOn
    have cb : ∀ x ∈ cube, x ∈ box01 := fun x hx => ⟨fun k => (hx k trivial).1.le, fun k => (hx k trivial).2.le⟩
    refine intgb (C := |B|) ((Measurable.ite (measurableSet_lt (measurable_pi_apply i) hβ) dg.measurable measurable_const).indicator cube_ms) (fun x => ?_) fun x hx => Set.indicator_of_notMem (fun h => hx (cb x h)) _
    unfold slabH
    by_cases hx : x ∈ cube
    · rw [Set.indicator_of_mem hx]; split_ifs
      · exact (hB x (cb x hx)).trans (le_abs_self _)
      · simp
    · rw [Set.indicator_of_notMem hx]; simp
  refine ⟨I, ?_⟩
  rw [fub i]
  refine (integral_prod_symm _ (fub_int i I)).trans ?_
  refine Eq.trans ?_ (integral_indicator (s := Sq) (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have mem : ∀ t, (i.insertNth t y : V3_D) ∈ cube ↔ t ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Sq := fun t => by
    unfold cube Sq; simp only [Set.mem_pi, Set.mem_univ, true_implies]
    rw [Fin.forall_iff_succAbove i]; simp
  by_cases hy : y ∈ Sq
  · obtain ⟨g0, g1⟩ := h01 y hy
    have cins : Continuous fun t : ℝ => (i.insertNth t y : V3_D) := (ins_cont2 i).comp (continuous_id.prodMk continuous_const)
    have e1 : ∀ t, slabH f i β (i.insertNth t y) = (Set.Ioo 0 (γ y)).indicator (fun t => fderiv ℝ f (i.insertNth t y) (E3 i)) t := fun t => by
      unfold slabH
      by_cases ht : t ∈ Set.Ioo 0 (γ y)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((mem t).2 ⟨⟨ht.1, ht.2.trans_le g1⟩, hy⟩), if_pos]
        rw [e, Fin.insertNth_apply_same]; exact ht.2
      · rw [Set.indicator_of_notMem ht]
        by_cases hc : (i.insertNth t y : V3_D) ∈ cube
        · rw [Set.indicator_of_mem hc, if_neg]
          rw [e, Fin.insertNth_apply_same]; exact fun h => ht ⟨((mem t).1 hc).1.1, h⟩
        · exact Set.indicator_of_notMem hc _
    show ∫ t, slabH f i β (i.insertNth t y) = Sq.indicator _ y
    rw [Set.indicator_of_mem hy]
    simp only [e1]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le g0]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (i.insertNth t y)) (fun t _ => ?_) ((dg.comp cins).intervalIntegrable _ _)
    have l : HasDerivAt (fun t : ℝ => (i.insertNth t y : V3_D)) (E3 i) t := by
      have : (fun t : ℝ => (i.insertNth t y : V3_D)) = fun t => (i.insertNth 0 y : V3_D) + t • E3 i := by
        funext t; rw [← upd_ins i 0 t]; ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [E3, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
      rw [this]; simpa using ((hasDerivAt_id t).smul_const (E3 i)).const_add (i.insertNth 0 y : V3_D)
    exact (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t l
  · show ∫ t, slabH f i β (i.insertNth t y) = Sq.indicator _ y
    rw [Set.indicator_of_notMem hy]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    exact Set.indicator_of_notMem (fun h => hy ((mem t).1 h).2) _

/-! ## The piecewise constant field -/
def U0 (a : Fin 3 → ℝ) (c1 c2 : ℝ) (x : V3_D) : V3_D :=
  ![a 0 + (if x 0 < x 1 then c1 else 0), a 1 - (if x 1 < x 0 then c1 else 0) + (if x 1 < x 2 then c2 else 0), a 2 - (if x 2 < x 1 then c2 else 0)]
theorem U0_meas (a : Fin 3 → ℝ) (c1 c2 : ℝ) : Measurable (U0 a c1 c2) := by
  have m : ∀ (i j : Fin 3) (c : ℝ), Measurable fun x : V3_D => if x i < x j then c else 0 := fun i j c => Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)) measurable_const measurable_const
  refine measurable_pi_lambda _ fun i => ?_
  unfold U0; fin_cases i <;> simp
  · exact (m 0 1 c1).const_add _
  · exact (((m 1 0 c1).const_sub _)).add (m 1 2 c2)
  · exact (m 2 1 c2).const_sub _
theorem U0_work (a : Fin 3 → ℝ) (c1 c2 : ℝ) {f : V3_D → ℝ} (hf : ContDiff ℝ 1 f) :
    IntegrableOn (fun x => ∑ i, U0 a c1 c2 x i * fderiv ℝ f x (E3 i)) cube ∧
    ∫ x in cube, ∑ i, U0 a c1 c2 x i * fderiv ℝ f x (E3 i) = ∑ i, a i * (Fc f i 1 - Fc f i 0) - c1 * Fc f 0 0 + (c1 - c2) * Fc f 1 0 + c2 * Fc f 2 0 := by
  have full := fun i => slab hf i (β := fun _ => 1) measurable_const (γ := fun _ => 1) (fun _ _ => rfl) fun _ _ => ⟨zero_le_one, le_rfl⟩
  have sq : ∀ y ∈ Sq, ∀ k, 0 ≤ y k ∧ y k ≤ 1 := fun y hy k => ⟨(hy k trivial).1.le, (hy k trivial).2.le⟩
  have s01 := slab hf 0 (β := fun x => x 1) (measurable_pi_apply 1) (γ := fun y => y 0) (fun _ _ => rfl) fun y hy => sq y hy 0
  have s10 := slab hf 1 (β := fun x => x 0) (measurable_pi_apply 0) (γ := fun y => y 0) (fun _ _ => rfl) fun y hy => sq y hy 0
  have s12 := slab hf 1 (β := fun x => x 2) (measurable_pi_apply 2) (γ := fun y => y 1) (fun _ _ => rfl) fun y hy => sq y hy 1
  have s21 := slab hf 2 (β := fun x => x 1) (measurable_pi_apply 1) (γ := fun y => y 1) (fun _ _ => rfl) fun y hy => sq y hy 1
  have spl : ∀ i (g : (Fin 2 → ℝ) → ℝ), Continuous g → ∫ y in Sq, (f (i.insertNth (g y) y) - f (i.insertNth 0 y)) = (∫ y in Sq, f (i.insertNth (g y) y)) - Fc f i 0 := fun i g hg =>
    integral_sub (Sq_int (hf.continuous.comp ((ins_cont2 i).comp (hg.prodMk continuous_id)))) (Sq_int (hf.continuous.comp ((ins_cont2 i).comp (continuous_const.prodMk continuous_id))))
  have E : cube.indicator (fun x => ∑ i, U0 a c1 c2 x i * fderiv ℝ f x (E3 i)) = fun x => (((a 0 * slabH f 0 (fun _ => 1) x + a 1 * slabH f 1 (fun _ => 1) x) + a 2 * slabH f 2 (fun _ => 1) x) +
      ((c1 * slabH f 0 (fun x => x 1) x - c1 * slabH f 1 (fun x => x 0) x) + (c2 * slabH f 1 (fun x => x 2) x - c2 * slabH f 2 (fun x => x 1) x))) := by
    funext x
    unfold slabH
    by_cases hx : x ∈ cube
    · simp only [Set.indicator_of_mem hx, if_pos (hx 0 trivial).2, if_pos (hx 1 trivial).2, if_pos (hx 2 trivial).2]
      rw [Fin.sum_univ_three]; simp only [U0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      split_ifs <;> ring
    · simp only [Set.indicator_of_notMem hx]; ring
  have i1 := (((full 0).1.const_mul (a 0)).add ((full 1).1.const_mul (a 1))).add ((full 2).1.const_mul (a 2))
  have i2 := (s01.1.const_mul c1).sub (s10.1.const_mul c1)
  have i3 := (s12.1.const_mul c2).sub (s21.1.const_mul c2)
  constructor
  · rw [← integrable_indicator_iff cube_ms, E]; exact i1.add (i2.add i3)
  · rw [← integral_indicator cube_ms, E]
    refine (integral_add i1 (i2.add i3)).trans ?_
    have h1 := (integral_add (((full 0).1.const_mul (a 0)).add ((full 1).1.const_mul (a 1))) ((full 2).1.const_mul (a 2)))
    have h1' := integral_add ((full 0).1.const_mul (a 0)) ((full 1).1.const_mul (a 1))
    have h2 := integral_add i2 i3
    have h2' := integral_sub (s01.1.const_mul c1) (s10.1.const_mul c1)
    have h2'' := integral_sub (s12.1.const_mul c2) (s21.1.const_mul c2)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at h1 h1' h2 h2' h2'' ⊢
    rw [h1, h1', h2, h2', h2'', (full 0).2, (full 1).2, (full 2).2, s01.2, s10.2, s12.2, s21.2]
    rw [spl 0 _ continuous_const, spl 1 _ continuous_const, spl 2 _ continuous_const, spl 0 _ (continuous_apply 0), spl 1 _ (continuous_apply 0), spl 1 _ (continuous_apply 1), spl 2 _ (continuous_apply 1)]
    have d1 : ∀ y : Fin 2 → ℝ, (Fin.insertNth (0 : Fin 3) (y 0) y : V3_D) = Fin.insertNth (1 : Fin 3) (y 0) y := fun y => by ext k; fin_cases k <;> rfl
    have d2 : ∀ y : Fin 2 → ℝ, (Fin.insertNth (1 : Fin 3) (y 1) y : V3_D) = Fin.insertNth (2 : Fin 3) (y 1) y := fun y => by ext k; fin_cases k <;> rfl
    simp only [d1, d2]
    rw [Fin.sum_univ_three]; unfold Fc; ring

/-! ## The constant flux system -/
def axis : Face → Fin 3 × ℝ
  | .x1lo => (0, 0) | .x1hi => (0, 1) | .x2lo => (1, 0) | .x2hi => (1, 1) | .tlo => (2, 0) | .thi => (2, 1)
theorem faceEmb_eq (f : Face) (p : ℝ × ℝ) : faceEmb f p = (axis f).1.insertNth (axis f).2 ![p.1, p.2] := by cases f <;> (ext k; fin_cases k <;> rfl)
theorem unit_tiles {F : ℝ × ℝ → ℝ} (h : Continuous F) (f : Face) (j : ℕ) :
    ∑ k ∈ Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j), ∫ p in unitSq ⟨f, j, k.1, k.2⟩, F p = ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, F p := by
  have h0 := two_pos' j
  have mem : ∀ (k : ℕ × ℕ) (p : ℝ × ℝ), p ∈ unitSq ⟨f, j, k.1, k.2⟩ ↔ (0 ≤ p.1 ∧ ⌊p.1 * 2 ^ j⌋₊ = k.1) ∧ (0 ≤ p.2 ∧ ⌊p.2 * 2 ^ j⌋₊ = k.2) := by
    have one : ∀ (n : ℕ) (r : ℝ), (n : ℝ) / 2 ^ j ≤ r ∧ r < (n + 1) / 2 ^ j ↔ 0 ≤ r ∧ ⌊r * 2 ^ j⌋₊ = n := fun n r => by
      rw [div_le_iff₀ h0, lt_div_iff₀ h0]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans a) h0, (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans a)).2 ⟨a, b⟩⟩
      · rintro ⟨p, e⟩; exact (Nat.floor_eq_iff (by positivity)).1 e
    intro k p; unfold unitSq; rw [Set.mem_prod, Set.mem_Ico, Set.mem_Ico]; exact and_congr (one _ _) (one _ _)
  have int : ∀ S : Set (ℝ × ℝ), S ⊆ Set.Icc 0 1 → IntegrableOn F S := fun S hS => (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS
  have lt : ∀ {r : ℝ}, 0 ≤ r → (⌊r * 2 ^ j⌋₊ < 2 ^ j ↔ r < 1) := fun {r} hr => by
    rw [Nat.floor_lt (by positivity)]; push_cast
    exact ⟨fun h => by by_contra hn; push_neg at hn; nlinarith, fun h => by nlinarith⟩
  have un : (⋃ k ∈ Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j), unitSq ⟨f, j, k.1, k.2⟩) = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    ext p
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_product, Finset.mem_range, mem, Set.mem_prod, Set.mem_Ico]
    constructor
    · rintro ⟨k, ⟨a, b⟩, ⟨c, d⟩, c', d'⟩
      exact ⟨⟨c, (lt c).1 (d ▸ a)⟩, c', (lt c').1 (d' ▸ b)⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨(⌊p.1 * 2 ^ j⌋₊, ⌊p.2 * 2 ^ j⌋₊), ⟨(lt a).2 b, (lt c).2 d⟩, ⟨a, rfl⟩, c, rfl⟩
  rw [← un, integral_biUnion_finset]
  · exact fun k _ => measurableSet_Ico.prod measurableSet_Ico
  · intro k _ k' _ hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    have a := (mem k p).1 hp; have b := (mem k' p).1 hp'
    exact Prod.ext (a.1.2.symm.trans b.1.2) (a.2.2.symm.trans b.2.2)
  · intro k hk
    refine int _ fun p hp => ?_
    have : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by rw [← un]; exact Set.mem_biUnion hk hp
    exact ⟨⟨this.1.1, this.2.1⟩, this.1.2.le, this.2.2.le⟩
theorem sq_Fc (f : V3_D → ℝ) (F : Face) : ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, f (faceEmb F p) = Fc f (axis F).1 (axis F).2 := by
  simp only [faceEmb_eq]
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × ℝ => f ((axis F).1.insertNth (axis F).2 ![p.1, p.2])) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
  rw [← h]
  unfold Fc
  have e : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = Set.univ.pi fun _ => Set.Ico 0 1 := by
    ext p; simp [Set.mem_prod, Fin.forall_fin_two, MeasurableEquiv.finTwoArrow]
  rw [e]
  have ae : (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) =ᵐ[volume] Sq := (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 2 => volume) (f := fun _ => 0) (g := fun _ => 1)).trans (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 => volume)).symm
  rw [setIntegral_congr_set ae]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show f _ = f _
  congr 2; ext k; fin_cases k <;> rfl
theorem pairJ_const (g : Face → ℝ) {f : V3_D → ℝ} (hf : Continuous f) (j : ℕ) : pairJ (fun T => g T.f / 4 ^ T.j) f j = ∑ F, g F * Fc f (axis F).1 (axis F).2 := by
  classical
  unfold pairJ tilesAt
  rw [Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun F _ => ?_
    have cE : Continuous (faceEmb F) := by refine continuous_pi fun k => ?_; cases F <;> fin_cases k <;> simp [faceEmb] <;> fun_prop
    rw [← sq_Fc f F, ← unit_tiles (F := fun p => f (faceEmb F p)) (hf.comp cE) F j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold tmean_D
    have : (4 : ℝ) ^ j ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
    simp only [Tile.mk.injEq, true_and] at h
    obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl
#print axioms U0_work
#print axioms pairJ_const
#print axioms hull_Cm
end FH.K
