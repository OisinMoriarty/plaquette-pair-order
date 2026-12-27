/-
FH.R6_Geo: **the clauses `Geo` of the class for `pmC`** (`geoC`): number of cells of a ball, barycentre, the trial law is a probability measure on the cubes of side at most a quarter of the periods, the geometry of a trial cube (`u/6` against `3u/8 - R/20 - 322`), `n_T ≤ 2R^6`; for `R₁ ≥ 3000`. No axioms, no `sorry`.
-/
import FH.R6_PmC
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FHG (er)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-! ## barycentre -/
lemma diam_pt {M : PM} {S : Finset M.Cell} {x y : M.Cell} (hx : x ∈ S) (hy : y ∈ S) : M.dist x y ≤ M.diam S := by
  classical
  refine le_csSup ?_ (.inr ⟨x, hx, y, hy, rfl⟩)
  refine ((Set.finite_singleton (0:ℝ)).union ((S ×ˢ S).finite_toSet.image fun p => M.dist p.1 p.2)).bddAbove.mono ?_
  rintro a (h | ⟨x, hx, y, hy, h⟩)
  · exact .inl h
  · exact .inr ⟨(x, y), by simp [hx, hy], h.symm⟩
lemma mean_le {ι : Type} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) {D : ℝ} (h : ∀ i ∈ S, |f i| ≤ D) : |(∑ i ∈ S, f i) / S.card| ≤ D := by
  have c : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [abs_div, abs_of_pos c, div_le_iff₀ c]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
theorem baryB (X : Finset (RC d J)) {D : ℝ} (hX : X.Nonempty) (h : ∀ x ∈ X, ∀ y ∈ X, dP d J (pos x) (pos y) ≤ D) : ∀ x ∈ X, dP d J (pos x) (baryC X) ≤ 2 * D := by
  classical
  intro x hx
  have p := hX.choose_spec
  have hc := fun c (hc : c ∈ X) => h c hc _ p
  have A : dP d J (pos hX.choose) (baryC X) ≤ D := by
    have e : ∀ a s : ℝ, a - (a + s) = -s := fun a s => by ring
    unfold baryC; rw [dif_pos hX]; unfold dP; dsimp only
    rw [e, e, e]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [cdf_symm dpos]; exact (cdf_le dpos _).trans (mean_le X hX _ fun c k => (le_max_left _ _).trans (hc c k))
    · rw [cdf_symm dpos]; exact (cdf_le dpos _).trans (mean_le X hX _ fun c k => ((le_max_left _ _).trans (le_max_right _ _)).trans (hc c k))
    · rw [cdf_symm dpos]; exact (cdf_le dpos _).trans (mean_le X hX _ fun c k => ((le_max_right _ _).trans (le_max_right _ _)).trans (hc c k))
  have := dP_tri (d := d) (J := J) (pos x) (pos hX.choose) (baryC X)
  linarith [hc x hx]
/-! ## the trial law -/
/-- what is known about a trial cube at `a`, radius `R` -/
structure Tb (a : ℝ × ℝ × ℝ) (R : ℝ) (Q : Box) : Prop where
  s1 : R ≤ Q.s ∧ Q.s ≤ 2 * R
  len : Q.len = Q.s
  L : Q.L1 = Q.L2 ∧ |(Q.L1 : ℝ) - Q.s| ≤ 128
  lat : Q.OnLattice
  x1 : |Q.x1 + ((Q.L1 : ℝ) - 1) / 2 - a.1| ≤ Q.s / 8 + 257
  x2 : |Q.x2 + ((Q.L2 : ℝ) - 1) / 2 - a.2.1| ≤ Q.s / 8 + 257
  t : |Q.t0 + Q.len / 2 - a.2.2| ≤ Q.s / 8
lemma rnd_le (o : ℤ) (up : Bool) (y : ℝ) : |(FHG.rndR o up y : ℝ) - y| ≤ 256 ∧ (b₀ : ℤ) ∣ FHG.rndR o up y - o := by
  unfold FHG.rndR
  have b : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  have f := Int.floor_le ((y - o) / b₀); have f2 := Int.lt_floor_add_one ((y - o) / b₀)
  have c := Int.le_ceil ((y - o) / b₀); have c2 := Int.ceil_lt_add_one ((y - o) / b₀)
  rw [b, div_le_iff₀ (by norm_num)] at c; rw [b, div_add_one (by norm_num), lt_div_iff₀ (by norm_num)] at c2
  rw [b, le_div_iff₀ (by norm_num)] at f; rw [b, div_lt_iff₀ (by norm_num)] at f2
  split_ifs
  · refine ⟨?_, ⟨⌈(y - o) / b₀⌉, by ring⟩⟩
    push_cast; rw [b, abs_le]; constructor <;> linarith
  · refine ⟨?_, ⟨⌊(y - o) / b₀⌋, by ring⟩⟩
    push_cast; rw [b, abs_le]; constructor <;> linarith
lemma Lof_le {u : ℝ} (hu : 0 ≤ u) : |(FHG.Lof u : ℝ) - u| ≤ 128 := by
  have b : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  have f := Nat.floor_le (show 0 ≤ u / b₀ + 1 / 2 by positivity); have f2 := Nat.lt_floor_add_one (u / (b₀ : ℝ) + 1 / 2)
  unfold FHG.Lof; push_cast
  rw [b] at *
  rw [abs_le]; constructor <;> linarith
theorem tb_cand (ph : Phase) (a : ℝ × ℝ × ℝ) {R u : ℝ} {v : FHG.V3} (hR : 0 < R) (h1 : R ≤ u) (h2 : u ≤ 2 * R) (hv : v ∈ FHG.cubeS (1 / 8) u) : Tb a R (FHG.cand ph a u v) := by
  have u0 : 0 < u := by linarith
  obtain ⟨⟨v1, v1'⟩, ⟨v2, v2'⟩, v3, v3'⟩ := hv
  have L := Lof_le u0.le
  have r1 := rnd_le ph.o.1 ph.up1 (a.1 + 1 / 2 + v.1 - FHG.Lof u / 2)
  have r2 := rnd_le ph.o.2 ph.up2 (a.2.1 + 1 / 2 + v.2.1 - FHG.Lof u / 2)
  have k1 := abs_le.1 r1.1; have k2 := abs_le.1 r2.1
  exact { s1 := ⟨h1, h2⟩, len := if_pos u0, L := ⟨rfl, L⟩
          lat := ⟨r1.2, r2.2, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
          x1 := by show |(FHG.rndR _ _ _ : ℝ) + ((FHG.Lof u : ℝ) - 1) / 2 - a.1| ≤ u / 8 + 257
                   rw [abs_le]; constructor <;> linarith
          x2 := by show |(FHG.rndR _ _ _ : ℝ) + ((FHG.Lof u : ℝ) - 1) / 2 - a.2.1| ≤ u / 8 + 257
                   rw [abs_le]; constructor <;> linarith
          t := by show |(a.2.2 + v.2.2 - u / 2) + (if 0 < u then u else 1) / 2 - a.2.2| ≤ u / 8
                  rw [if_pos u0, abs_le]; constructor <;> linarith }
lemma Tb.cube {a : ℝ × ℝ × ℝ} {R : ℝ} {Q : Box} (h : Tb a R Q) (hR : 1 ≤ R) (h200 : 200 * R ≤ min (d : ℝ) J) (h3 : 3000 ≤ R) : Q.IsCube ∧ 1 ≤ Q.s ∧ 4 * Q.s ≤ d ∧ 4 * Q.s ≤ J ∧ 2 * Q.L1 ≤ d := by
  obtain ⟨d1, d2⟩ := le_min_iff.1 h200
  have := h.s1; have L := abs_le.1 h.L.2
  refine ⟨⟨h.lat, h.L.1, by have := h.L.2; norm_num [b₀]; exact this, h.len⟩, by linarith, by linarith, by linarith, ?_⟩
  have : (2 * (Q.L1 : ℝ)) ≤ d := by linarith
  exact_mod_cast this
/-- measurability of the coordinates -/
lemma box_m {α : Type} [MeasurableSpace α] : Measurable (fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.t0, Q.len, Q.s), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev))) := comap_measurable _
lemma tb_meas (a : ℝ × ℝ × ℝ) (R : ℝ) : MeasurableSet {Q : Box | Tb a R Q} := by
  have m := box_m (α := ℝ)
  have m1 : Measurable fun Q : Box => Q.x1 := (measurable_fst.comp measurable_fst).comp m
  have m2 : Measurable fun Q : Box => Q.x2 := (measurable_fst.comp (measurable_snd.comp measurable_fst)).comp m
  have m3 : Measurable fun Q : Box => Q.L1 := (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp m
  have m4 : Measurable fun Q : Box => Q.L2 := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp m
  have m5 : Measurable fun Q : Box => Q.t0 := (measurable_fst.comp (measurable_fst.comp measurable_snd)).comp m
  have m6 : Measurable fun Q : Box => Q.len := (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp m
  have m7 : Measurable fun Q : Box => Q.s := (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp m
  have m8 : Measurable fun Q : Box => Q.ph.o := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp m
  have r1 : Measurable fun Q : Box => (Q.x1 : ℝ) := measurable_from_top.comp m1
  have r2 : Measurable fun Q : Box => (Q.x2 : ℝ) := measurable_from_top.comp m2
  have r3 : Measurable fun Q : Box => ((Q.L1 : ℕ) : ℝ) := measurable_from_top.comp m3
  have r4 : Measurable fun Q : Box => (Q.L2 : ℝ) := measurable_from_top.comp m4
  have ab : Measurable fun x : ℝ => |x| := continuous_abs.measurable
  have lt : MeasurableSet {Q : Box | Q.OnLattice} := by
    have : Measurable fun Q : Box => (Q.x1, Q.x2, Q.ph.o, Q.L1, Q.L2) := m1.prodMk (m2.prodMk (m8.prodMk (m3.prodMk m4)))
    exact this (MeasurableSet.of_discrete (s := {p : ℤ × ℤ × (ℤ × ℤ) × ℕ × ℕ | (b₀ : ℤ) ∣ p.1 - p.2.2.1.1 ∧ (b₀ : ℤ) ∣ p.2.1 - p.2.2.1.2 ∧ b₀ ∣ p.2.2.2.1 ∧ b₀ ∣ p.2.2.2.2}))
  have e : {Q : Box | Tb a R Q} = {Q | (R ≤ Q.s ∧ Q.s ≤ 2 * R) ∧ Q.len = Q.s ∧ (Q.L1 = Q.L2 ∧ |(Q.L1 : ℝ) - Q.s| ≤ 128) ∧ Q.OnLattice ∧
      |Q.x1 + ((Q.L1 : ℝ) - 1) / 2 - a.1| ≤ Q.s / 8 + 257 ∧ |Q.x2 + ((Q.L2 : ℝ) - 1) / 2 - a.2.1| ≤ Q.s / 8 + 257 ∧ |Q.t0 + Q.len / 2 - a.2.2| ≤ Q.s / 8} := by
    ext Q; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
  rw [e]
  refine ((measurableSet_le measurable_const m7).inter (measurableSet_le m7 measurable_const)).inter ((measurableSet_eq_fun m6 m7).inter ((((m3.prodMk m4) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | p.1 = p.2}))).inter (measurableSet_le (ab.comp (Measurable.sub r3 m7)) measurable_const)).inter (lt.inter
    ((measurableSet_le (ab.comp ((r1.add ((Measurable.sub_const r3 1).div_const 2)).sub_const _)) ((m7.div_const 8).add_const _)).inter ((measurableSet_le (ab.comp ((r2.add ((Measurable.sub_const r4 1).div_const 2)).sub_const _)) ((m7.div_const 8).add_const _)).inter
      (measurableSet_le (ab.comp ((m5.add (m6.div_const 2)).sub_const _)) (m7.div_const 8)))))))
lemma fl_m : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun k => by rw [Int.preimage_floor_singleton]; exact measurableSet_Ico
lemma ce_m : Measurable (Int.ceil : ℝ → ℤ) := measurable_to_countable' fun k => by rw [Int.preimage_ceil_singleton]; exact measurableSet_Ioc
lemma nf_m : Measurable (Nat.floor : ℝ → ℕ) := by
  have : (Nat.floor : ℝ → ℕ) = Int.toNat ∘ Int.floor := by funext x; exact (Int.floor_toNat x).symm
  rw [this]; exact measurable_from_top.comp fl_m
lemma rnd_meas (o : ℤ) (up : Bool) : Measurable (FHG.rndR o up) := by
  unfold FHG.rndR
  have h : Measurable fun y : ℝ => (y - o) / b₀ := (measurable_id.sub_const _).div_const _
  have t : Measurable fun k : ℤ => o + (b₀ : ℤ) * k := measurable_from_top
  split_ifs
  · exact t.comp (ce_m.comp h)
  · exact t.comp (fl_m.comp h)
theorem cand_meas (ph : Phase) (a : ℝ × ℝ × ℝ) : Measurable fun p : ℝ × FHG.V3 => FHG.cand ph a p.1 p.2 := by
  suffices H : Measurable fun p : ℝ × FHG.V3 => (fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.t0, Q.len, Q.s), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev))) (FHG.cand ph a p.1 p.2) by
    rintro s ⟨t, ht, rfl⟩; exact H ht
  have u : Measurable fun p : ℝ × FHG.V3 => p.1 := measurable_fst
  have v1 : Measurable fun p : ℝ × FHG.V3 => p.2.1 := measurable_fst.comp measurable_snd
  have v2 : Measurable fun p : ℝ × FHG.V3 => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have v3 : Measurable fun p : ℝ × FHG.V3 => p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have L : Measurable FHG.Lof := by
    unfold FHG.Lof
    have t : Measurable fun k : ℕ => b₀ * k := measurable_from_top
    exact t.comp (nf_m.comp ((measurable_id.div_const _).add_const _))
  have L' : Measurable fun p : ℝ × FHG.V3 => FHG.Lof p.1 := L.comp u
  have Lr : Measurable fun p : ℝ × FHG.V3 => (FHG.Lof p.1 : ℝ) := measurable_from_top.comp L'
  refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk L' L'))) (Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ u)) (show Measurable fun _ : ℝ × FHG.V3 => (ph.o, ph.up1, ph.up2, ph.rev) from measurable_const))
  · exact (rnd_meas _ _).comp ((v1.const_add _).sub (Lr.div_const _))
  · exact (rnd_meas _ _).comp ((v2.const_add _).sub (Lr.div_const _))
  · exact (v3.const_add _).sub (u.div_const _)
  · exact Measurable.ite (measurableSet_lt measurable_const u) u measurable_const
lemma supp_meas (R : ℝ) : MeasurableSet {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} := by
  have u : Measurable fun p : ℝ × FHG.V3 => p.1 := measurable_fst
  have v1 : Measurable fun p : ℝ × FHG.V3 => p.2.1 := measurable_fst.comp measurable_snd
  have v2 : Measurable fun p : ℝ × FHG.V3 => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have v3 : Measurable fun p : ℝ × FHG.V3 => p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have l : Measurable fun p : ℝ × FHG.V3 => -(1 / 8 * p.1) := (u.const_mul _).neg
  have h : Measurable fun p : ℝ × FHG.V3 => 1 / 8 * p.1 := u.const_mul _
  exact (measurableSet_le measurable_const u).inter ((measurableSet_le u measurable_const).inter (((measurableSet_le l v1).inter (measurableSet_le v1 h)).inter
    (((measurableSet_le l v2).inter (measurableSet_le v2 h)).inter ((measurableSet_le l v3).inter (measurableSet_le v3 h)))))
theorem lawT_prob (c : Cv8) (a : ℝ × ℝ × ℝ) {R : ℝ} (hR : 0 < R) : lawT c a R Set.univ = 1 := by
  have wm : Measurable fun p : ℝ × FHG.V3 => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3) := ((((measurable_fst.div_const _).inv.pow_const 3)).const_mul _).ennreal_ofReal
  unfold lawT
  rw [Measure.map_apply (cand_meas _ _) MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_indicator (supp_meas R), Measure.volume_eq_prod,
    lintegral_prod _ (wm.indicator (supp_meas R)).aemeasurable]
  have e : ∀ u : ℝ, ∫⁻ v : FHG.V3, Set.indicator {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} (fun p => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3)) (u, v) = Set.indicator (Set.Icc R (2 * R)) (fun _ => er R⁻¹) u := fun u => by
    by_cases hu : u ∈ Set.Icc R (2 * R)
    · rw [Set.indicator_of_mem hu]
      have u0 : 0 < u := lt_of_lt_of_le hR hu.1
      have : (fun v : FHG.V3 => Set.indicator {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} (fun p => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3)) (u, v)) = Set.indicator (FHG.cubeS (1 / 8) u) fun _ => er (R⁻¹ * (u / 4)⁻¹ ^ 3) := by
        funext v
        by_cases hv : v ∈ FHG.cubeS (1 / 8) u
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (show (u, v) ∈ {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} from ⟨hu.1, hu.2, hv⟩)]
        · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem fun h => hv h.2.2]
      have mc : MeasurableSet (FHG.cubeS (1 / 8) u) := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
      rw [this, lintegral_indicator mc, lintegral_const, Measure.restrict_apply_univ]
      have hv : volume (FHG.cubeS (1 / 8) u) = er (u / 4) * (er (u / 4) * er (u / 4)) := by
        unfold FHG.cubeS; rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        rw [show 1 / 8 * u - -(1 / 8 * u) = u / 4 by ring]
      rw [hv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    · rw [Set.indicator_of_notMem hu, lintegral_congr (g := fun _ => 0) fun v => Set.indicator_of_notMem (fun h => hu ⟨h.1, h.2.1⟩) _, lintegral_zero]
  rw [lintegral_congr e, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), show R⁻¹ * (2 * R - R) = 1 by field_simp; ring, ENNReal.ofReal_one]
theorem lawT_ae (c : Cv8) (a : ℝ × ℝ × ℝ) {R : ℝ} (hR : 0 < R) : ∀ᵐ Q ∂lawT c a R, Tb a R Q := by
  unfold lawT
  rw [ae_map_iff (cand_meas _ _).aemeasurable (tb_meas a R)]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (supp_meas R)] with p hp
  exact tb_cand _ a hR hp.1 hp.2.1 hp.2.2
lemma cb_meas : MeasurableSet {Q : Box | Q.IsCube ∧ 1 ≤ Q.s ∧ 4 * Q.s ≤ d ∧ 4 * Q.s ≤ J ∧ 2 * Q.L1 ≤ d} := by
  have m := box_m (α := ℝ)
  have m1 : Measurable fun Q : Box => Q.x1 := (measurable_fst.comp measurable_fst).comp m
  have m2 : Measurable fun Q : Box => Q.x2 := (measurable_fst.comp (measurable_snd.comp measurable_fst)).comp m
  have m3 : Measurable fun Q : Box => Q.L1 := (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp m
  have m4 : Measurable fun Q : Box => Q.L2 := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp m
  have m6 : Measurable fun Q : Box => Q.len := (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp m
  have m7 : Measurable fun Q : Box => Q.s := (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp m
  have m8 : Measurable fun Q : Box => Q.ph.o := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp m
  have r3 : Measurable fun Q : Box => ((Q.L1 : ℕ) : ℝ) := measurable_from_top.comp m3
  have ab : Measurable fun x : ℝ => |x| := continuous_abs.measurable
  have lt : MeasurableSet {Q : Box | Q.OnLattice} := by
    have : Measurable fun Q : Box => (Q.x1, Q.x2, Q.ph.o, Q.L1, Q.L2) := m1.prodMk (m2.prodMk (m8.prodMk (m3.prodMk m4)))
    exact this (MeasurableSet.of_discrete (s := {p : ℤ × ℤ × (ℤ × ℤ) × ℕ × ℕ | (b₀ : ℤ) ∣ p.1 - p.2.2.1.1 ∧ (b₀ : ℤ) ∣ p.2.1 - p.2.2.1.2 ∧ b₀ ∣ p.2.2.2.1 ∧ b₀ ∣ p.2.2.2.2}))
  exact (lt.inter (((m3.prodMk m4) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | p.1 = p.2}))).inter ((measurableSet_le (ab.comp (Measurable.sub r3 m7)) measurable_const).inter (measurableSet_eq_fun m6 m7)))).inter ((measurableSet_le measurable_const m7).inter
    ((measurableSet_le (m7.const_mul 4) measurable_const).inter ((measurableSet_le (m7.const_mul 4) measurable_const).inter (m3 (MeasurableSet.of_discrete (s := {n : ℕ | 2 * n ≤ d}))))))
theorem lawC (c : Cv8) (a : ℝ × ℝ × ℝ) {R : ℝ} (h3 : 3000 ≤ R) (h : 200 * R ≤ min (d : ℝ) J) :
    IsProbabilityMeasure ((lawT c a R).comap (Subtype.val : CbB d J → Box)) ∧ ∀ᵐ Q ∂(lawT c a R).comap (Subtype.val : CbB d J → Box), Tb a R Q.1 := by
  have me : MeasurableEmbedding (Subtype.val : CbB d J → Box) := MeasurableEmbedding.subtype_coe cb_meas
  have ae := lawT_ae c a (show 0 < R by linarith)
  refine ⟨⟨?_⟩, ?_⟩
  · rw [me.comap_apply, Set.image_univ, Subtype.range_coe_subtype, ← lawT_prob c a (show 0 < R by linarith)]
    refine measure_congr ?_
    filter_upwards [ae] with Q hQ
    exact propext ⟨fun _ => trivial, fun _ => hQ.cube (by linarith) h h3⟩
  · rw [ae_iff, me.comap_apply]
    refine measure_mono_null ?_ ae
    rintro _ ⟨Q, hQ, rfl⟩; exact hQ
/-! ## a trial cube -/
lemma rl {p : ℝ} (hp : 0 < p) {x c a e D : ℝ} (h1 : |cdf p (x - a)| ≤ D) (h2 : |c - a| ≤ e) : |cdf p (x - c)| ≤ D + e := by
  have := cdf_tri hp (x - a) (a - c)
  rw [show x - a + (a - c) = x - c by ring] at this
  have k := cdf_le hp (a - c); rw [abs_sub_comm] at k; linarith
theorem trialC {a : ℝ × ℝ × ℝ} {R : ℝ} {Q : Box} (h : Tb a R Q) (h3 : 3000 ≤ R) :
    cls' (d := d) (J := J) Q ⊆ Bl a (2 * R) ∧ ∀ z ∈ Bl (d := d) (J := J) a (R / 20), z ∈ cls' (d := d) (J := J) Q ∧ Q.s / 6 ≤ dep Q z := by
  have s1 := h.s1; have L := abs_le.1 h.L.2; have ln := h.len
  have L2 : (Q.L2 : ℝ) = Q.L1 := by rw [h.L.1]
  have x1 := h.x1; have x2 := h.x2; have t := h.t
  constructor
  · intro z hz
    obtain ⟨h1, h2, h4⟩ := (Finset.mem_filter.1 hz).2
    dsimp only [rlc] at h1 h2 h4
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le ?_ (max_le ?_ ?_)⟩
    · have q := rl dpos h1.le ((abs_sub_comm _ _).trans_le x1); linarith
    · have q := rl dpos h2.le ((abs_sub_comm _ _).trans_le x2); linarith
    · have q := rl dpos h4.le ((abs_sub_comm _ _).trans_le t); linarith
  · intro z hz
    have k := (Finset.mem_filter.1 hz).2
    unfold dP at k; rw [max_le_iff, max_le_iff] at k
    obtain ⟨k1, k2, k3⟩ := k
    have k1 := rl dpos k1 x1; have k2 := rl dpos k2 x2; have k3 := rl dpos k3 t
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · show |cdf d _| < _; linarith
    · show |cdf d _| < _; linarith
    · show |cdf J _| < _; linarith
    · show _ ≤ min ((Q.L1:ℝ) / 2 - |cdf d _|) (min (Q.L2 / 2 - |cdf d _|) (Q.len / 2 - |cdf J _|)) - 1 / 2
      rw [le_sub_iff_add_le]
      refine le_min ?_ (le_min ?_ ?_) <;> linarith
/-! ## number of trials -/
lemma nT_le (P : Params) (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) (H : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) : (⌈TT P H R ^ 2⌉₊ : ℝ) ≤ 2 * R ^ 6 := by
  have a0 : 0 ≤ amp P H R := (Real.rpow_nonneg (by linarith) _).trans (le_max_left _ _)
  have a1 : amp P H R ≤ 1 := max_le (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)) ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)))
  have R3 : 0 ≤ R ^ 3 := by positivity
  have T0 : 0 ≤ TT P H R := by unfold TT; positivity
  have T1 : TT P H R ≤ R ^ 3 := by unfold TT; exact mul_le_of_le_one_left R3 (pow_le_one₀ a0 a1)
  have T2 : TT P H R ^ 2 ≤ R ^ 6 := (pow_le_pow_left₀ T0 T1 2).trans_eq (by ring)
  have := Nat.ceil_lt_add_one (sq_nonneg (TT P H R))
  have : 1 ≤ R ^ 6 := one_le_pow₀ hR
  linarith
/-- **`Geo` for `pmC`** -/
theorem geoC (P : Params) (hor : Bool) {Cv R₁ : ℝ} (hC : 256 ≤ Cv) (h3 : 3000 ≤ R₁) (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) : Geo (pmC d J P hor) Cv R₁ where
  ball_card a ρ h := ball_cardC P hor hC a h
  bary S R hS hR hp hD := fun x hx => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := baryB (d := d) (J := J) S (D := R / 50) hS.1 (fun x hx y hy => (diam_pt (M := pmC d J P hor) hx hy).trans hD) x hx
    refine this.trans ?_; linarith
  prob c a R hR hp := (lawC c a (h3.trans hR) hp).1
  trial c a R hR hp := (lawC c a (h3.trans hR) hp).2.mono fun Q hQ => ⟨hQ.s1.1, hQ.s1.2, trialC hQ (h3.trans hR)⟩
  nT g R hR := nT_le P hγ hθ _ (by linarith)
end FH.R6
#print axioms FH.R6.geoC
