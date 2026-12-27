/-
FH.R6_Fj: **the coefficient `f_Z` is measurable in history and configuration together** (`f_jm`) **and reads `S_Z` only** (`f_reads`): clauses of Definition C.3 for `F_0`. No axioms, no `sorry`.
-/
import FH.R6_Mm
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
section sysm
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
instance (Y : Sys S) : Countable Y.Disc := by unfold Sys.Disc; infer_instance
open Classical in
def rs (c : Y.Disc) (ω : Y.Ω) : Fin c.1 → ℝ := if h : ω.1 = c then h ▸ ω.2 else 0
lemma rs_eq (c : Y.Disc) (t : Fin c.1 → ℝ) : rs c (⟨c, t⟩ : Y.Ω) = t := by unfold rs; rw [dif_pos rfl]
lemma rs_meas (c : Y.Disc) : Measurable (rs c) := by
  refine meas_sigma fun c' => ?_
  by_cases h : c' = c
  · subst h
    have : (fun t : Fin c'.1 → ℝ => rs c' (⟨c', t⟩ : Y.Ω)) = id := funext fun t => rs_eq c' t
    rw [this]; exact measurable_id
  · have : (fun t : Fin c'.1 → ℝ => rs c (⟨c', t⟩ : Y.Ω)) = fun _ => 0 := funext fun t => dif_neg h
    rw [this]; exact measurable_const
theorem sys_prod {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : β × Y.Ω → γ} (h : ∀ c : Y.Disc, Measurable fun p : β × (Fin c.1 → ℝ) => f (p.1, ⟨c, p.2⟩)) : Measurable f := by
  intro s hs
  have : f ⁻¹' s = ⋃ c : Y.Disc, {p | p.2.1 = c} ∩ (fun p : β × Y.Ω => (p.1, rs c p.2)) ⁻¹' ((fun p : β × (Fin c.1 → ℝ) => f (p.1, ⟨c, p.2⟩)) ⁻¹' s) := by
    ext ⟨b, ⟨c, t⟩⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨c, rfl, by rw [rs_eq]; exact h⟩, fun ⟨c', h1, h2⟩ => by subst h1; rw [rs_eq] at h2; exact h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun c => (measurable_snd (FH.PC.fib_meas Y c)).inter ((measurable_fst.prodMk ((rs_meas c).comp measurable_snd)) (h c hs))
/-- the failed labels are jointly measurable in time and configuration -/
lemma stt_jm (x : S) (p : Option Y.Λ → Prop) : MeasurableSet {z : ℝ × Y.Ω | p (stt z.2 z.1 x)} := by
  refine measurableSet_setOf.2 (sys_prod fun c => ?_)
  exact (measurable_from_top (f := fun k : ℕ => p (stk c.2.1 c.2.2 k x))).comp ((Nt_meas2 c.1).comp (measurable_snd.prodMk measurable_fst))
end sysm
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- a rational just after `t`, before the next of finitely many times -/
lemma rat_after (A : Finset ℝ) {t T : ℝ} (h : t < T) : ∃ q : ℚ, t < q ∧ (q:ℝ) < T ∧ ∀ s ∈ A, s ≤ q ↔ s ≤ t := by
  classical
  let B := insert T (A.filter fun s => t < s)
  have ne : B.Nonempty := Finset.insert_nonempty _ _
  have lt : t < B.min' ne := by
    rw [Finset.lt_min'_iff]; intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact h
    · exact (Finset.mem_filter.1 hs).2
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn lt
  refine ⟨q, h1, h2.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _)), fun s hs => ⟨fun a => ?_, fun a => a.trans h1.le⟩⟩
  by_contra c
  have := Finset.min'_le B s (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, not_le.1 c⟩))
  linarith
section fj
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool)
local notation "𝐘" => Ysy b ε hor d
lemma stt_cong {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} (θ : Y.Ω) {s t : ℝ} (h : ∀ k, θ.2 k ≤ s ↔ θ.2 k ≤ t) : stt θ s = stt θ t := by
  unfold stt Nt; congr 2; exact Finset.filter_congr fun k _ => h k
lemma vl_cong (ω : Hs d) (x : Pl d) {s t : ℝ} (h : ∀ k, ω.2 k ≤ s ↔ ω.2 k ≤ t) : vl ω x s = vl ω x t := by
  unfold vl
  have : (Finset.univ.filter fun i => ω.2 i ≤ s ∧ (tu (ω.1.2.2 i) x).isSome = true) = Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true := Finset.filter_congr fun k _ => by rw [h k]
  rw [this]
/-- the veto at rational times -/
lemma veto_rat (ω : Hs d) (θ : (𝐘).Ω) : veto b ε hor d J ω θ ↔ (∀ i x, isMk (ω.1.2.2 i) = false → (tu (ω.1.2.2 i) x).isSome = true → stt θ (ω.2 i) (x : Sl d) = none) ∧
    ∀ x : Sl d, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < J → stt θ q x ≠ none → vl ω x q = .e := by
  classical
  refine and_congr Iff.rfl ⟨fun h x q => h x q, fun h x t t0 tJ hs => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := rat_after (Finset.univ.image ω.2 ∪ Finset.univ.image θ.2) tJ
  have a := stt_cong θ (s := q) (t := t) fun k => h3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have c := vl_cong ω x (s := q) (t := t) fun k => h3 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  rw [← c]; exact h x q (t0.trans h1) h2 (by rw [a]; exact hs)
lemma veto_jm : MeasurableSet {p : Hs d × (𝐘).Ω | veto b ε hor d J p.1 p.2} := by
  have e : {p : Hs d × (𝐘).Ω | veto b ε hor d J p.1 p.2} = {p : Hs d × (𝐘).Ω | ∀ i x, isMk (p.1.1.2.2 i) = false → (tu (p.1.1.2.2 i) x).isSome = true → stt p.2 (p.1.2 i) (x : Sl d) = none} ∩
      ⋂ x : Sl d, ⋂ q : ℚ, {p : Hs d × (𝐘).Ω | 0 < (q:ℝ) → (q:ℝ) < J → stt p.2 q x ≠ none → vl p.1 x q = .e} := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]; exact veto_rat b ε hor p.1 p.2
  rw [e]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun x => MeasurableSet.iInter fun q => ?_)
  · refine measurableSet_setOf.2 (hs_prod fun c => ?_)
    show Measurable fun p : (Fin c.1 → ℝ) × (𝐘).Ω => ∀ (i : Fin c.1) (x : Pl d), isMk (c.2.2 i) = false → (tu (c.2.2 i) x).isSome = true → stt p.2 (p.1 i) (x : Sl d) = none
    refine Measurable.forall fun i => Measurable.forall fun x => measurable_const.imp (measurable_const.imp ?_)
    have mp : Measurable fun p : (Fin c.1 → ℝ) × (𝐘).Ω => (p.1 i, p.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact measurableSet_setOf.1 (mp (stt_jm (Y := 𝐘) (x : Sl d) fun o => o = none))
  · refine measurableSet_setOf.2 (measurable_const.imp (measurable_const.imp (Measurable.imp ?_ ?_)))
    · exact (measurableSet_setOf.1 (stt_jm (Y := 𝐘) x fun o => o ≠ none)).comp (measurable_const.prodMk measurable_snd)
    · exact (measurableSet_setOf.1 (vl_ms x q .e)).comp measurable_fst
lemma cfg_m (Z : Finset (Sl d × Fin J)) : MeasurableSet {θ : (𝐘).Ω | cfg b ε hor d J Z θ} := by
  classical
  have e : {θ : (𝐘).Ω | cfg b ε hor d J Z θ} = {θ : (𝐘).Ω | θ.2 ∈ Simp θ.1.1 J} ∩ ⋃ Z' ∈ Z.powerset, {θ : (𝐘).Ω | Valid true θ ∧ foot 1 J θ = Z'} := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_powerset, cfg]
    exact ⟨fun h => ⟨h.2.1, _, h.2.2, h.1, rfl⟩, fun ⟨h1, Z', h2, h3, h4⟩ => ⟨h3, h1, h4 ▸ h2⟩⟩
  rw [e]
  exact (MeasurableSpace.measurableSet_iInf.2 fun c => simp_meas c.1 J).inter (Finset.measurableSet_biUnion _ fun Z' _ => FH.PC.foot_meas J Z')
lemma swF_m (P : Params) (y : C.Fld) : Measurable (swF b ε P hor d J y) := by
  unfold swF
  refine (disc_meas (Y := 𝐘) fun c => ∏ k, sg (sgnv (⟨c, 0⟩ : (𝐘).Ω) k) * ((D.τ : ℂ) * Lt.fy y (c.2.1 k).1 * sit b (FHG.tor d) ((c.2.1 k).1.mat D ε hor) (c.2.1 k).2.2 (c.2.1 k).2.1)).mul (Complex.measurable_exp.comp (Measurable.add ?_ (measurable_const.mul (Complex.measurable_ofReal.comp ?_))))
  · exact (Complex.measurable_ofReal.comp (int_meas (Y := 𝐘) (Nat.cast_nonneg J) fun η => ∑ x, (η x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l)).neg
  · exact int_meas (Y := 𝐘) (Nat.cast_nonneg J) fun η => ∑ x, (η x).elim 0 fun l => b.q l
open Classical in
theorem f0_jm (P : Params) (κ : ℝ) (Z : Finset (Sl d × Fin J)) (y : C.Fld) : Measurable fun p : Hs d × (𝐘).Ω => if cfg b ε hor d J Z p.2 then f0 b ε P hor d J κ Z p.1 p.2 y else 0 := by
  refine Measurable.ite (measurable_snd (cfg_m b ε hor Z)) ?_ measurable_const
  unfold f0
  refine (((measurable_const.mul (Complex.measurable_ofReal.comp ((tilt_meas (Y := 𝐘) zero_le_one).inv.comp measurable_snd)))).mul ?_).mul (Measurable.ite (veto_jm b ε hor) measurable_const measurable_const)
  exact ((swF_m b ε hor P y).comp measurable_snd).div (Complex.measurable_ofReal.comp ((jet_meas (Y := 𝐘) _ (by positivity)).comp measurable_snd))
/-- a failed site is in the footprint -/
lemma foot_of {θ : (𝐘).Ω} {x : Sl d} {t : ℝ} (h0 : 0 ≤ t) (hJ : t < J) (h : stt θ t x ≠ none) : (x, tj J ⌊t⌋) ∈ foot 1 J θ := by
  classical
  have f0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0
  have fJ : ⌊t⌋ < J := Int.floor_lt.2 (by exact_mod_cast hJ)
  have e : (((tj J ⌊t⌋ : Fin J) : ℕ) : ℝ) = (⌊t⌋ : ℝ) := by
    have : (((tj J ⌊t⌋ : Fin J) : ℕ) : ℤ) = ⌊t⌋ := by show (((⌊t⌋ % J).toNat : ℕ) : ℤ) = _; rw [Int.emod_eq_of_lt f0 fJ, Int.toNat_of_nonneg f0]
    exact_mod_cast this
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := rat_after (Finset.univ.image θ.2) (Int.lt_floor_add_one t)
  have s : Set.Ioo t q ⊆ Fset 1 θ x (tj J ⌊t⌋ : Fin J) := fun s hs => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [e, mul_one]; exact (Int.floor_le t).trans hs.1.le
    · rw [e, mul_one]; exact hs.2.trans h2
    · rw [stt_cong θ (s := s) (t := t) fun k => ⟨fun a => (h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1 (a.trans hs.2.le), fun a => a.trans hs.1.le⟩]; exact h
  refine lt_of_lt_of_le ?_ (measure_mono s)
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
/-- the cell of a failed point is in `S_Z` -/
lemma cell_of {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hf : foot 1 J θ ⊆ Z) {x : Sl d} {t : ℝ} (h0 : 0 ≤ t) (hJ : t < J) (h : stt θ t x ≠ none) : (cellR (x, t) : RC d J) ∈ SZr d J Z := by
  have m := hf (foot_of b ε hor h0 hJ h)
  refine (@Finset.mem_filter _ _ (fun a => Classical.propDecidable _) _ _).2 ⟨Finset.mem_univ _, ?_⟩
  unfold cellR; split_ifs with c
  · refine Or.inr ?_
    have : nxt (d := d) (J := J) (x, tj J (⌊t⌋ - 1)) 2 = (x, tj J ⌊t⌋) := by
      refine Prod.ext rfl (Fin.ext ?_)
      show ((((((⌊t⌋ - 1) % J).toNat : ℕ) : ℤ) + 1) % J).toNat = (⌊t⌋ % J).toNat
      have hJ0 : (J:ℤ) ≠ 0 := by have := NeZero.pos J; omega
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hJ0), Int.emod_add_emod, sub_add_cancel]
    show nxt (d := d) (J := J) (x, tj J (⌊t⌋ - 1)) 2 ∈ Z
    rw [this]; exact m
  · exact m
lemma veto_reads {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hf : foot 1 J θ ⊆ Z) {ω ω' : HB d J} (h : agB (SZr d J Z) ω ω') (v : veto b ε hor d J ω.1 θ) : veto b ε hor d J ω'.1 θ := by
  refine ⟨fun i x m s => ?_, fun x t t0 tJ hs => ?_⟩
  · by_contra c
    have ht := ω'.2.tm i
    have hc := cell_of b ε hor hf ht.1.le ht.2 c
    have a := (h.1 x _ ht.1 ht.2 hc).2 (ω'.1.1.2.2 i) (by
      unfold tu at s; rw [Option.isSome_map] at s
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 s
      exact ⟨u, List.mem_of_find?_eq_some hu, by simpa using List.find?_some hu⟩)
    obtain ⟨i', e⟩ := List.mem_ofFn.1 (a.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
    have e1 : ω.1.2 i' = ω'.1.2 i := congrArg Prod.fst e
    have e2 : ω.1.1.2.2 i' = ω'.1.1.2.2 i := congrArg Prod.snd e
    exact c (by rw [← e1]; exact v.1 i' x (by rw [e2]; exact m) (by rw [e2]; exact s))
  · rw [← (h.1 x t t0 tJ (cell_of b ε hor hf t0.le tJ hs)).1]; exact v.2 x t t0 tJ hs
lemma ag_symm {X : Finset (RC d J)} {ω ω' : HB d J} (h : agB X ω ω') : agB X ω' ω :=
  ⟨fun x t a c e => ⟨(h.1 x t a c e).1.symm, fun k l => ((h.1 x t a c e).2 k l).symm⟩, fun x a => (h.2 x a).symm⟩
open Classical in
theorem f_reads (P : Params) (κ : ℝ) (Z : Finset (Sl d × Fin J)) {ω ω' : HB d J} (h : agB (SZr d J Z) ω ω') (θ : (𝐘).Ω) (y : C.Fld) :
    (if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω.1 θ y else 0) = if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω'.1 θ y else 0 := by
  split_ifs with c
  · unfold f0; congr 1
    exact if_congr ⟨veto_reads b ε hor c.2.2 h, veto_reads b ε hor c.2.2 (ag_symm h)⟩ rfl rfl
  · rfl
end fj
end FH.R6
#print axioms FH.R6.f0_jm
#print axioms FH.R6.f_reads
