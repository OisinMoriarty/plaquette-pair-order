/-
FH.SY_Law: **symmetries of the trial law** (proof of C.11(c), l. 1268: "The law of q is invariant because c is uniform on a set stable under γ, and the shifts are symmetric").
* R8: `FHG.cand` (and the copies in B_Defs, F_Defs) now rounds `a + v + 1/2 - L/2`, since the faces lie between sites (l. 486). Then the law with convention `c` goes to the law with convention `γc`, exactly: `lawR_refl1`, `lawR_refl2`, `lawR_rev`,
  `lawR_trans`; the averaged law is invariant (`refl_lawR`), also on the cubes of `pmC` (`refl_lawC`). Before the repair this was refuted (`not_refl_law`, in FinalReview/Lean/FH/SY_Law.lean; that proof does not apply any more). `candR = cand`, `lawR = lawT` are kept as names.
* The current law has the symmetries `lawT_rev` (time reversal), `lawT_trans` (integer translations in space, all translations in time).
No axioms, no `sorry`.
-/
import FH.R6_Geo
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY
/-! ## cubes under the symmetries -/
/-- offsets are kept in `0..255` -/
def rfB1 (Q : Box) : Box := { Q with x1 := 1 - Q.x1 - Q.L1, ph := { Q.ph with o := ((1 - Q.ph.o.1) % 256, Q.ph.o.2), up1 := !Q.ph.up1 } }
def rfB2 (Q : Box) : Box := { Q with x2 := 1 - Q.x2 - Q.L2, ph := { Q.ph with o := (Q.ph.o.1, (1 - Q.ph.o.2) % 256), up2 := !Q.ph.up2 } }
def rvB (Q : Box) : Box := { Q with t0 := -Q.t0 - Q.len, ph := { Q.ph with rev := !Q.ph.rev } }
def trB (e : ℤ × ℤ) (s : ℝ) (Q : Box) : Box := { Q with x1 := Q.x1 + e.1, x2 := Q.x2 + e.2, t0 := Q.t0 + s, ph := { Q.ph with o := ((Q.ph.o.1 + e.1) % 256, (Q.ph.o.2 + e.2) % 256) } }
/-- sites of the reflected cube: `x ↦ -x` -/
theorem rfB1_sites (Q : Box) (x : Site) : x ∈ (rfB1 Q).sites ↔ (-x.1, x.2) ∈ Q.sites := by
  simp only [Box.sites, rfB1, Finset.mem_product, Finset.mem_Ico]; constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨by omega, by omega⟩, c⟩
theorem rfB2_sites (Q : Box) (x : Site) : x ∈ (rfB2 Q).sites ↔ (x.1, -x.2) ∈ Q.sites := by
  simp only [Box.sites, rfB2, Finset.mem_product, Finset.mem_Ico]; constructor <;> rintro ⟨c, ⟨a, b⟩⟩ <;> exact ⟨c, ⟨by omega, by omega⟩⟩
/-- conventions -/
def fo (n : ℤ) : Fin b₀ := ⟨(n % 256).toNat, by have := Int.emod_nonneg n (b := 256) (by norm_num); have := Int.emod_lt_of_pos n (b := 256) (by norm_num); show _ < 256; omega⟩
lemma fo_v (n : ℤ) : (((fo n : Fin b₀) : ℕ) : ℤ) = n % 256 := Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))
def rc1 (c : Cv8) : Cv8 := ((fo (1 - (c.1.1 : ℕ)), c.1.2), !c.2.1, c.2.2.1, c.2.2.2)
def rc2 (c : Cv8) : Cv8 := ((c.1.1, fo (1 - (c.1.2 : ℕ))), c.2.1, !c.2.2.1, c.2.2.2)
def rcv (c : Cv8) : Cv8 := (c.1, c.2.1, c.2.2.1, !c.2.2.2)
def tc' (e : ℤ × ℤ) (c : Cv8) : Cv8 := ((fo ((c.1.1 : ℕ) + e.1), fo ((c.1.2 : ℕ) + e.2)), c.2)
lemma fo_fo (f : Fin b₀) (n : ℤ) (h : (256 : ℤ) ∣ n - (f : ℕ)) : fo n = f := by
  apply Fin.ext; have h1 := fo_v n; have h2 : (f : ℕ) < 256 := f.2; omega
theorem rc1_inv (c : Cv8) : rc1 (rc1 c) = c := by
  obtain ⟨⟨o, o'⟩, u, u', r⟩ := c
  have e : fo (1 - (((fo (1 - (o : ℕ)) : Fin b₀) : ℕ) : ℤ)) = o := fo_fo _ _ (by rw [fo_v]; omega)
  simp only [rc1, e, Bool.not_not]
theorem rc2_inv (c : Cv8) : rc2 (rc2 c) = c := by
  obtain ⟨⟨o, o'⟩, u, u', r⟩ := c
  have e : fo (1 - (((fo (1 - (o' : ℕ)) : Fin b₀) : ℕ) : ℤ)) = o' := fo_fo _ _ (by rw [fo_v]; omega)
  simp only [rc2, e, Bool.not_not]
theorem rcv_inv (c : Cv8) : rcv (rcv c) = c := by simp [rcv]
/-! ## rounding -/
/-- R8: this is `cand`: the corner is rounded after the shift `1/2` from faces to sites -/
def candR (ph : Phase) (x : FHG.V3) (u : ℝ) (v : FHG.V3) : Box := FHG.cand ph x u v
lemma b0r : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
lemma b0z : ((b₀ : ℕ) : ℤ) = 256 := by norm_num [b₀]
lemma rnd_mod {o o' : ℤ} (h : (256 : ℤ) ∣ o' - o) (up : Bool) (y : ℝ) : FHG.rndR o' up y = FHG.rndR o up y := by
  obtain ⟨k, hk⟩ := h
  have e : (y - o') / (b₀ : ℕ) = (y - o) / (b₀ : ℕ) - (k : ℤ) := by rw [b0r, show o' = o + 256 * k by omega]; push_cast; ring
  unfold FHG.rndR; rw [e, Int.ceil_sub_intCast, Int.floor_sub_intCast, b0z]; split_ifs <;> omega
lemma rnd_add (o e : ℤ) (up : Bool) (y : ℝ) : FHG.rndR (o + e) up (y + e) = FHG.rndR o up y + e := by
  unfold FHG.rndR; rw [show y + (e : ℝ) - ((o + e : ℤ) : ℝ) = y - o by push_cast; ring]; split_ifs <;> ring
/-- the reflected corner of an interval of `256 k` sites -/
lemma rnd_refl (o : ℤ) (up : Bool) (z : ℝ) (k : ℕ) : FHG.rndR (1 - o) (!up) (-z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2) = 1 - FHG.rndR o up (z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2) - ((b₀ * k : ℕ) : ℤ) := by
  have e : (-z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2 - ((1 - o : ℤ) : ℝ)) / (b₀ : ℕ) = -((z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2 - o) / (b₀ : ℕ)) - (k : ℤ) := by rw [Nat.cast_mul, b0r]; push_cast; ring
  unfold FHG.rndR; rw [e, Int.ceil_sub_intCast, Int.floor_sub_intCast, Int.ceil_neg, Int.floor_neg, Nat.cast_mul (α := ℤ), b0z]
  generalize ⌈(z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2 - o) / (b₀ : ℕ)⌉ = A
  generalize ⌊(z + 1 / 2 - ((b₀ * k : ℕ) : ℝ) / 2 - o) / (b₀ : ℕ)⌋ = B
  cases up
  · show 1 - o + 256 * (-B - (k:ℤ)) = 1 - (o + 256 * B) - 256 * k; ring
  · show 1 - o + 256 * (-A - (k:ℤ)) = 1 - (o + 256 * A) - 256 * k; ring
theorem candR_refl1 (c : Cv8) (x : FHG.V3) (u : ℝ) (v : FHG.V3) : candR (phs (rc1 c)) (-x.1, x.2) u (-v.1, v.2) = rfB1 (candR (phs c) x u v) := by
  have h : FHG.rndR ((fo (1 - (c.1.1 : ℕ)) : Fin b₀) : ℕ) (!c.2.1) (-x.1 + 1 / 2 + -v.1 - (FHG.Lof u : ℕ) / 2) = 1 - FHG.rndR (c.1.1 : ℕ) c.2.1 (x.1 + 1 / 2 + v.1 - (FHG.Lof u : ℕ) / 2) - (FHG.Lof u : ℕ) := by
    rw [rnd_mod (o := 1 - (c.1.1 : ℕ)) (by rw [fo_v]; omega)]
    have := rnd_refl (c.1.1 : ℕ) c.2.1 (x.1 + v.1) ⌊u / b₀ + 1 / 2⌋₊
    unfold FHG.Lof
    rw [show -x.1 + 1 / 2 + -v.1 = -(x.1 + v.1) + 1 / 2 by ring, show x.1 + 1 / 2 + v.1 = x.1 + v.1 + 1 / 2 by ring]; exact this
  unfold candR rfB1 FHG.cand
  simp only [phs, rc1, Box.mk.injEq, Phase.mk.injEq, Prod.mk.injEq, and_true, true_and]
  exact ⟨h, fo_v _⟩
theorem candR_refl2 (c : Cv8) (x : FHG.V3) (u : ℝ) (v : FHG.V3) : candR (phs (rc2 c)) (x.1, -x.2.1, x.2.2) u (v.1, -v.2.1, v.2.2) = rfB2 (candR (phs c) x u v) := by
  have h : FHG.rndR ((fo (1 - (c.1.2 : ℕ)) : Fin b₀) : ℕ) (!c.2.2.1) (-x.2.1 + 1 / 2 + -v.2.1 - (FHG.Lof u : ℕ) / 2) = 1 - FHG.rndR (c.1.2 : ℕ) c.2.2.1 (x.2.1 + 1 / 2 + v.2.1 - (FHG.Lof u : ℕ) / 2) - (FHG.Lof u : ℕ) := by
    rw [rnd_mod (o := 1 - (c.1.2 : ℕ)) (by rw [fo_v]; omega)]
    have := rnd_refl (c.1.2 : ℕ) c.2.2.1 (x.2.1 + v.2.1) ⌊u / b₀ + 1 / 2⌋₊
    unfold FHG.Lof
    rw [show -x.2.1 + 1 / 2 + -v.2.1 = -(x.2.1 + v.2.1) + 1 / 2 by ring, show x.2.1 + 1 / 2 + v.2.1 = x.2.1 + v.2.1 + 1 / 2 by ring]; exact this
  unfold candR rfB2 FHG.cand
  simp only [phs, rc2, Box.mk.injEq, Phase.mk.injEq, Prod.mk.injEq, and_true, true_and]
  exact ⟨h, fo_v _⟩
theorem cand_rev (c : Cv8) (x : FHG.V3) {u : ℝ} (hu : 0 < u) (v : FHG.V3) : FHG.cand (phs (rcv c)) (x.1, x.2.1, -x.2.2) u (v.1, v.2.1, -v.2.2) = rvB (FHG.cand (phs c) x u v) := by
  unfold rvB FHG.cand
  simp only [phs, rcv, if_pos hu, Box.mk.injEq, and_true, true_and]
  ring
theorem cand_trans (e : ℤ × ℤ) (s : ℝ) (c : Cv8) (x : FHG.V3) (u : ℝ) (v : FHG.V3) : FHG.cand (phs (tc' e c)) (x.1 + e.1, x.2.1 + e.2, x.2.2 + s) u v = trB e s (FHG.cand (phs c) x u v) := by
  have h1 : FHG.rndR ((fo ((c.1.1 : ℕ) + e.1) : Fin b₀) : ℕ) c.2.1 (x.1 + e.1 + 1 / 2 + v.1 - (FHG.Lof u : ℕ) / 2) = FHG.rndR (c.1.1 : ℕ) c.2.1 (x.1 + 1 / 2 + v.1 - (FHG.Lof u : ℕ) / 2) + e.1 := by
    rw [rnd_mod (o := (c.1.1 : ℕ) + e.1) (by rw [fo_v]; omega), ← rnd_add]; congr 1; ring
  have h2 : FHG.rndR ((fo ((c.1.2 : ℕ) + e.2) : Fin b₀) : ℕ) c.2.2.1 (x.2.1 + e.2 + 1 / 2 + v.2.1 - (FHG.Lof u : ℕ) / 2) = FHG.rndR (c.1.2 : ℕ) c.2.2.1 (x.2.1 + 1 / 2 + v.2.1 - (FHG.Lof u : ℕ) / 2) + e.2 := by
    rw [rnd_mod (o := (c.1.2 : ℕ) + e.2) (by rw [fo_v]; omega), ← rnd_add]; congr 1; ring
  unfold trB FHG.cand
  simp only [phs, tc', Box.mk.injEq, Phase.mk.injEq, Prod.mk.injEq, and_true, true_and]
  exact ⟨h1, h2, by ring, fo_v _, fo_v _⟩
/-! ## measures -/
/-- side and shifts: the reference measure of `lawT` -/
def bsM (R : ℝ) : Measure (ℝ × FHG.V3) := ((volume : Measure (ℝ × FHG.V3)).restrict {p | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1}).withDensity fun p => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3)
lemma lawT_bs (c : Cv8) (a : FHG.V3) (R : ℝ) : lawT c a R = (bsM R).map fun p => FHG.cand (phs c) a p.1 p.2 := rfl
/-- **the repaired trial law** -/
def lawR (c : Cv8) (a : FHG.V3) (R : ℝ) : Measure Box := lawT c a R
theorem lawR_eq (c : Cv8) (a : FHG.V3) (R : ℝ) : lawR c a R = lawT c a R := rfl
lemma rho_m (R : ℝ) : Measurable fun p : ℝ × FHG.V3 => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3) := ((((measurable_fst.div_const _).inv.pow_const 3)).const_mul _).ennreal_ofReal
lemma bsM_ap (R : ℝ) {s : Set (ℝ × FHG.V3)} (hs : MeasurableSet s) : bsM R s = ∫⁻ p, {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1}.indicator (fun p => s.indicator (fun p => er (R⁻¹ * (p.1 / 4)⁻¹ ^ 3)) p) p := by
  unfold bsM; rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_indicator (supp_meas R)]
/-- the reference measure is invariant under volume preserving maps that keep `u` and the cube of shifts -/
lemma bsM_map (R : ℝ) {T : ℝ × FHG.V3 → ℝ × FHG.V3} (hT : MeasurePreserving T volume volume) (h1 : ∀ p, (T p).1 = p.1) (h2 : ∀ p, (T p).2 ∈ FHG.cubeS (1 / 8) p.1 ↔ p.2 ∈ FHG.cubeS (1 / 8) p.1) : (bsM R).map T = bsM R := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT.measurable hs, bsM_ap R (hT.measurable hs), bsM_ap R hs, ← hT.lintegral_comp (((rho_m R).indicator hs).indicator (supp_meas R))]
  refine lintegral_congr fun p => ?_
  by_cases a : R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1
  · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} from a), Set.indicator_of_mem (show T p ∈ {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} from ⟨by rw [h1]; exact a.1, by rw [h1]; exact a.2.1, by rw [h1]; exact (h2 p).2 a.2.2⟩)]
    by_cases b : T p ∈ s
    · rw [Set.indicator_of_mem b, Set.indicator_of_mem (show p ∈ T ⁻¹' s from b), h1]
    · rw [Set.indicator_of_notMem b, Set.indicator_of_notMem (show p ∉ T ⁻¹' s from b)]
  · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} from a), Set.indicator_of_notMem (show T p ∉ {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1 / 8) p.1} from fun b => a ⟨by have := b.1; rwa [h1] at this, by have := b.2.1; rwa [h1] at this, by have := b.2.2; rw [h1] at this; exact (h2 p).1 this⟩)]
lemma bsM_pos (R : ℝ) (hR : 0 < R) : ∀ᵐ p ∂bsM R, 0 < p.1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (supp_meas R)] with p hp
  exact hR.trans_le hp.1
/-- transport of a law along a symmetry of the reference measure -/
lemma law_push {R : ℝ} {C C' : ℝ × FHG.V3 → Box} (hC : Measurable C) (hC' : Measurable C') {f : Box → Box} (hf : Measurable f) {T : ℝ × FHG.V3 → ℝ × FHG.V3} (hT : Measurable T) (hB : (bsM R).map T = bsM R)
    (h : ∀ᵐ p ∂bsM R, C' (T p) = f (C p)) : ((bsM R).map C).map f = (bsM R).map C' := by
  rw [Measure.map_map hf hC]; conv_rhs => rw [← hB, Measure.map_map hC' hT]
  exact Measure.map_congr (h.mono fun p hp => hp.symm)
lemma mp1 : MeasurePreserving (fun p : ℝ × FHG.V3 => ((p.1, (-p.2.1, p.2.2)) : ℝ × FHG.V3)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure (ℝ × ℝ))))
lemma mp2 : MeasurePreserving (fun p : ℝ × FHG.V3 => ((p.1, (p.2.1, (-p.2.2.1, p.2.2.2))) : ℝ × FHG.V3)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod ((MeasurePreserving.id (volume : Measure ℝ)).prod ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure ℝ))))
lemma mp3 : MeasurePreserving (fun p : ℝ × FHG.V3 => ((p.1, (p.2.1, (p.2.2.1, -p.2.2.2))) : ℝ × FHG.V3)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod ((MeasurePreserving.id (volume : Measure ℝ)).prod ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))))
lemma icc_neg (r x : ℝ) : -x ∈ Set.Icc (-r) r ↔ x ∈ Set.Icc (-r) r := by simp only [Set.mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
/-! ## the maps of cubes are measurable -/
lemma to_box {α : Type*} [MeasurableSpace α] {f : α → Box} (H : Measurable fun p => (((f p).x1, (f p).x2, (f p).L1, (f p).L2), ((f p).t0, (f p).len, (f p).s), ((f p).ph.o, (f p).ph.up1, (f p).ph.up2, (f p).ph.rev))) : Measurable f := by
  rintro s ⟨t, ht, rfl⟩; exact H ht
lemma box_parts : (Measurable fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev))) ∧ (Measurable fun Q : Box => Q.t0) ∧ (Measurable fun Q : Box => Q.len) ∧ Measurable fun Q : Box => Q.s := by
  have h : Measurable fun Q : Box => ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.t0, Q.len, Q.s), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev)) := comap_measurable _
  have r := measurable_fst.comp (measurable_snd.comp h)
  exact ⟨(measurable_fst.comp h).prodMk (measurable_snd.comp (measurable_snd.comp h)), measurable_fst.comp r, measurable_fst.comp (measurable_snd.comp r), measurable_snd.comp (measurable_snd.comp r)⟩
abbrev Dsc := (ℤ × ℤ × ℕ × ℕ) × ((ℤ × ℤ) × Bool × Bool × Bool)
lemma box_map {f : Box → Box} (φ : Dsc → Dsc) (h : ∀ Q, (((f Q).x1, (f Q).x2, (f Q).L1, (f Q).L2), ((f Q).ph.o, (f Q).ph.up1, (f Q).ph.up2, (f Q).ph.rev)) = φ ((Q.x1, Q.x2, Q.L1, Q.L2), (Q.ph.o, Q.ph.up1, Q.ph.up2, Q.ph.rev)))
    (h0 : Measurable fun Q => (f Q).t0) (h1 : Measurable fun Q => (f Q).len) (h2 : Measurable fun Q => (f Q).s) : Measurable f := by
  obtain ⟨b, -⟩ := box_parts
  have k : Measurable fun Q => (((f Q).x1, (f Q).x2, (f Q).L1, (f Q).L2), ((f Q).ph.o, (f Q).ph.up1, (f Q).ph.up2, (f Q).ph.rev)) := by
    simp only [h]; exact (Measurable.of_discrete (f := φ)).comp b
  exact to_box ((measurable_fst.comp k).prodMk ((h0.prodMk (h1.prodMk h2)).prodMk (measurable_snd.comp k)))
lemma rfB1_m : Measurable rfB1 := box_map (fun q => ((1 - q.1.1 - q.1.2.2.1, q.1.2), (((1 - q.2.1.1) % 256, q.2.1.2), !q.2.2.1, q.2.2.2))) (fun _ => rfl) box_parts.2.1 box_parts.2.2.1 box_parts.2.2.2
lemma rfB2_m : Measurable rfB2 := box_map (fun q => ((q.1.1, 1 - q.1.2.1 - q.1.2.2.2, q.1.2.2), ((q.2.1.1, (1 - q.2.1.2) % 256), q.2.2.1, !q.2.2.2.1, q.2.2.2.2))) (fun _ => rfl) box_parts.2.1 box_parts.2.2.1 box_parts.2.2.2
lemma rvB_m : Measurable rvB := box_map (fun q => (q.1, (q.2.1, q.2.2.1, q.2.2.2.1, !q.2.2.2.2))) (fun _ => rfl) (box_parts.2.1.neg.sub box_parts.2.2.1) box_parts.2.2.1 box_parts.2.2.2
lemma trB_m (e : ℤ × ℤ) (s : ℝ) : Measurable (trB e s) := box_map (fun q => ((q.1.1 + e.1, q.1.2.1 + e.2, q.1.2.2), (((q.2.1.1 + e.1) % 256, (q.2.1.2 + e.2) % 256), q.2.2))) (fun _ => rfl) (box_parts.2.1.add_const s) box_parts.2.2.1 box_parts.2.2.2
/-! ## invariance -/
/-- **the repaired law goes to the law at the reflected centre with the reflected convention** -/
theorem lawR_refl1 (c : Cv8) (a : FHG.V3) (R : ℝ) : (lawR c a R).map rfB1 = lawR (rc1 c) (-a.1, a.2) R :=
  law_push (cand_meas _ _) (cand_meas _ _) rfB1_m mp1.measurable (bsM_map R mp1 (fun _ => rfl) fun p => by simp only [FHG.cubeS, Set.mem_prod, icc_neg]) (Filter.Eventually.of_forall fun p => candR_refl1 c a p.1 p.2)
theorem lawR_refl2 (c : Cv8) (a : FHG.V3) (R : ℝ) : (lawR c a R).map rfB2 = lawR (rc2 c) (a.1, -a.2.1, a.2.2) R :=
  law_push (cand_meas _ _) (cand_meas _ _) rfB2_m mp2.measurable (bsM_map R mp2 (fun _ => rfl) fun p => by simp only [FHG.cubeS, Set.mem_prod, icc_neg]) (Filter.Eventually.of_forall fun p => candR_refl2 c a p.1 p.2)
theorem lawT_rev (c : Cv8) (a : FHG.V3) {R : ℝ} (hR : 0 < R) : (lawT c a R).map rvB = lawT (rcv c) (a.1, a.2.1, -a.2.2) R :=
  law_push (cand_meas _ _) (cand_meas _ _) rvB_m mp3.measurable (bsM_map R mp3 (fun _ => rfl) fun p => by simp only [FHG.cubeS, Set.mem_prod, icc_neg]) ((bsM_pos R hR).mono fun p hp => cand_rev c a hp p.2)
theorem lawT_trans (e : ℤ × ℤ) (s : ℝ) (c : Cv8) (a : FHG.V3) (R : ℝ) : (lawT c a R).map (trB e s) = lawT (tc' e c) (a.1 + e.1, a.2.1 + e.2, a.2.2 + s) R :=
  law_push (cand_meas _ _) (cand_meas _ _) (trB_m e s) measurable_id Measure.map_id (Filter.Eventually.of_forall fun p => cand_trans e s c a p.1 p.2)
theorem lawR_rev (c : Cv8) (a : FHG.V3) {R : ℝ} (hR : 0 < R) : (lawR c a R).map rvB = lawR (rcv c) (a.1, a.2.1, -a.2.2) R := by
  rw [lawR_eq, lawR_eq]; exact lawT_rev c _ hR
theorem lawR_trans (e : ℤ × ℤ) (s : ℝ) (c : Cv8) (a : FHG.V3) (R : ℝ) : (lawR c a R).map (trB e s) = lawR (tc' e c) (a.1 + e.1, a.2.1 + e.2, a.2.2 + s) R := by
  rw [lawR_eq, lawR_eq, lawT_trans]
lemma sum_ap {ι α : Type} [Fintype ι] [MeasurableSpace α] (f : ι → Measure α) (s : Set α) : (∑ c, f c) s = ∑ c, f c s := Measure.finset_sum_apply _ _ _
lemma sum_z {ι α : Type} [Fintype ι] [MeasurableSpace α] (f : ι → Measure α) (s : Set α) : (∑ c, f c) s = 0 ↔ ∀ c, f c s = 0 := by rw [sum_ap, Finset.sum_eq_zero_iff]; simp
/-- the laws as a function of the convention -/
def lw (a : FHG.V3) (R : ℝ) : Cv8 → Measure Box := fun c => lawT c a R
lemma lw_sum (a : FHG.V3) (R : ℝ) : (∑ c : Cv8, lawT c a R) = ∑ c, lw a R c := rfl
def lwR (a : FHG.V3) (R : ℝ) : Cv8 → Measure Box := fun c => lawR c a R
lemma lwR_sum (a : FHG.V3) (R : ℝ) : (∑ c : Cv8, lawR c a R) = ∑ c, lwR a R c := rfl
lemma sum_map (f h : Cv8 → Measure Box) (E : Cv8 ≃ Cv8) {φ : Box → Box} (hφ : Measurable φ) (e : ∀ c, (f c).map φ = h (E c)) : (∑ c, f c).map φ = ∑ c, h c := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hφ hs, sum_ap, sum_ap, ← Equiv.sum_comp E fun c => h c s]
  exact Finset.sum_congr rfl fun c _ => by rw [← Measure.map_apply hφ hs, e]
/-- the repaired law averages to a reflection invariant law -/
theorem refl_lawR (a : FHG.V3) (R : ℝ) : (∑ c : Cv8, lawR c a R).map rfB1 = ∑ c : Cv8, lawR c (-a.1, a.2) R := by
  rw [lwR_sum, lwR_sum]
  exact sum_map (lwR a R) (lwR (-a.1, a.2) R) ⟨rc1, rc1, rc1_inv, rc1_inv⟩ rfB1_m fun c => lawR_refl1 c a R
/-! ## the cubes of `pmC` -/
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma dvd_m {o : ℤ} {x L : ℤ} (h : (b₀ : ℤ) ∣ x - o) (hL : (b₀ : ℤ) ∣ L) : (b₀ : ℤ) ∣ 1 - x - L - (1 - o) % 256 := by rw [b0z] at *; omega
/-- the cubes of `pmC` are stable under the reflection -/
def rfC1 (Q : CbB d J) : CbB d J := ⟨rfB1 Q.1, ⟨⟨dvd_m Q.2.1.1.1 (by exact_mod_cast Q.2.1.1.2.2.1), Q.2.1.1.2.1, Q.2.1.1.2.2.1, Q.2.1.1.2.2.2⟩, Q.2.1.2.1, Q.2.1.2.2.1, Q.2.1.2.2.2⟩, Q.2.2⟩
/-- the law of one trial cube of `pmC` as a function of the convention -/
def lwC (d J : ℕ) [NeZero d] [NeZero J] (a : FHG.V3) (R : ℝ) : Cv8 → Measure (CbB d J) := fun c => (lawT c a R).comap Subtype.val
theorem lwC_eq (P : Params) (hor : Bool) (c : Cv8) (a : FHG.V3) (R : ℝ) : (pmC d J P hor).law c a R = lwC d J a R c := rfl
/-- **the trial law of `pmC` (`lwC_eq`) is reflection invariant** for the uniform convention, at every radius `≥ 3000` allowed on the torus -/
theorem refl_lawC (a : FHG.V3) {R : ℝ} (h3 : 3000 ≤ R) (h : 200 * R ≤ min (d : ℝ) J) :
    (∑ c : Cv8, lwC d J a R c).map (rfC1 (d := d) (J := J)) = ∑ c : Cv8, lwC d J (-a.1, a.2) R c := by
  have hR : 0 < R := by linarith
  have me : MeasurableEmbedding (Subtype.val : CbB d J → Box) := MeasurableEmbedding.subtype_coe cb_meas
  have back : ∀ (a : FHG.V3) (c : Cv8), (lwC d J a R c).map (Subtype.val : CbB d J → Box) = lawT c a R := fun a c => by
    show ((lawT c a R).comap Subtype.val).map Subtype.val = _
    rw [me.map_comap, Subtype.range_coe_subtype]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [lawT_ae c a hR] with Q hQ
    exact hQ.cube (by linarith) h h3
  have rm : Measurable (rfC1 (d := d) (J := J)) := (rfB1_m.comp measurable_subtype_coe).subtype_mk
  have sm : ∀ a, (∑ c : Cv8, lwC d J a R c).map (Subtype.val : CbB d J → Box) = ∑ c, lwR a R c := fun a => by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_subtype_coe hs, sum_ap, sum_ap]
    exact Finset.sum_congr rfl fun c _ => by rw [← Measure.map_apply measurable_subtype_coe hs]; exact congrArg (fun μ : Measure Box => μ s) (back a c)
  have e : ((∑ c : Cv8, lwC d J a R c).map (rfC1 (d := d) (J := J))).map (Subtype.val : CbB d J → Box) = (∑ c : Cv8, lwC d J (-a.1, a.2) R c).map Subtype.val := by
    rw [sm, Measure.map_map measurable_subtype_coe rm, ← lwR_sum, ← refl_lawR, lwR_sum, ← sm a, Measure.map_map rfB1_m measurable_subtype_coe]; rfl
  rw [← me.comap_map ((∑ c : Cv8, lwC d J a R c).map (rfC1 (d := d) (J := J))), e, me.comap_map]
end FH.SY
#print axioms FH.SY.lawR_refl1
#print axioms FH.SY.lawR_refl2
#print axioms FH.SY.lawT_rev
#print axioms FH.SY.lawT_trans
#print axioms FH.SY.refl_lawR
#print axioms FH.SY.refl_lawC
