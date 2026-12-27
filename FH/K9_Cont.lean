/-
K9_Cont. One-sided limits of the density primitive B of `C86Q.path` at the
retained histories. Input as in `C86Q.TT.left` (H9T, moments, EarlierT).
* `tick_ae`   almost surely no event sits at an integer time;
* `B_right`   B(k,.) is right continuous on [0,1), at every good history;
* `B_left_at` B(k,.) is left continuous at t if no event sits at k+t;
* `seam`      a.s., for all cells and sites, B(k,s) -> B(k,1) as s -> 1 from
              the left, so the left limit at 1 is the value.
-/
import FH.C86Q_TPath
import FH.General_Law

open MeasureTheory Filter FH.C Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

/-! ### no event at an integer time -/
def Off {d : ℕ} (ω : Hs d) : Prop := ∀ i (n : ℕ), ω.2 i ≠ n

theorem off_meas {d : ℕ} [NeZero d] : MeasurableSet {ω : Hs d | Off ω} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun c => ?_
  change MeasurableSet {u : Fin c.1 → ℝ | ∀ i n, u i ≠ (n : ℕ)}
  refine measurableSet_setOf.mpr (Measurable.forall fun i => Measurable.forall fun n => ?_)
  have m : Measurable fun u : Fin c.1 → ℝ => u i := measurable_pi_apply _
  exact measurableSet_setOf.mp ((measurableSet_eq_fun m measurable_const).compl)

theorem vol_off (n : ℕ) : ∀ᵐ t : Fin n → ℝ, ∀ i (m : ℕ), t i ≠ m := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ?_
  have q := Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i (m:ℝ)
  refine measure_mono_null (fun t ht => ?_) q
  exact not_not.1 ht

theorem hc_off {d J : ℕ} [NeZero d] [NeZero J] (α : R6.KT d) {n : ℕ} (ev : Fin n → EvT d) (ts : Fin n → ℝ)
    (h : ∀ i (m : ℕ), ts i ≠ m) : Off (PD.hc (unB (∅ : Finset (MkB d J))) α ev ts) := by
  intro i m he
  have hi : ((PD.hc (unB (∅ : Finset (MkB d J))) α ev ts).2 i, (PD.hc (unB (∅ : Finset (MkB d J))) α ev ts).1.2.2 i) ∈
      acs (PD.hc (unB (∅ : Finset (MkB d J))) α ev ts) := List.mem_ofFn.2 ⟨i, rfl⟩
  revert hi
  generalize (PD.hc (unB (∅ : Finset (MkB d J))) α ev ts).1.2.2 i = a
  rw [he]
  intro hi
  change ((m:ℝ),a) ∈ acs (mkH α (skt (lf ev ts ++ unB ∅))) at hi
  rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append] at hi
  rcases hi with hi | hi
  · obtain ⟨j,hj⟩ := mem_lf.mp hi
    exact h j m (Prod.mk.inj hj).1
  · obtain ⟨z,hz,_⟩ := mem_unB.mp hi
    simp at hz

theorem tick_ae (P : Params) (d J : ℕ) [NeZero d] [NeZero J] : ∀ᵐ ω ∂muB P J 0 (∅ : Finset (MkB d J)), Off ω.1 := by
  apply FH.RiskH.General.ae_from_lint off_meas
  rw [PD.muB_lint P 0 ∅ (H := {ω : Hs d | ¬ Off ω}.indicator 1) (measurable_one.indicator off_meas.compl)]
  refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.mpr fun n => Finset.sum_eq_zero fun ev _ => ?_
  rw [lintegral_congr_ae (g := fun _ => 0) ?_]
  · simp
  · filter_upwards [ae_restrict_of_ae (vol_off n)] with t ht
    split_ifs
    · rw [Set.indicator_of_notMem (not_not.mpr (hc_off α ev t ht)), mul_zero]
    · rfl

/-! ### the primitives of the events -/
section evs
variable {d : ℕ}
theorem evs_zero_right (a : Ac d → ℝ) (k : ℕ) (t : ℝ) (ω : Hs d) : ∀ᶠ u in 𝓝[>] t, evs a k t u ω = 0 := by
  have h : ∀ᶠ u in 𝓝[>] t, ∀ j, ω.2 j ≤ k + u → ω.2 j ≤ k + t := by
    refine eventually_all.2 fun j => ?_
    rcases le_or_gt (ω.2 j) (k+t) with h | h
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [(eventually_lt_nhds (by linarith : t < ω.2 j - k)).filter_mono nhdsWithin_le_nhds] with u hu h'
      linarith
  filter_upwards [h] with u hu
  exact Finset.sum_eq_zero fun j _ => if_neg fun h => absurd (hu j h.2) (not_le.2 h.1)

theorem evs_zero_left (a : Ac d → ℝ) (k : ℕ) {t : ℝ} {ω : Hs d} (hn : ∀ j, ω.2 j ≠ k + t) : ∀ᶠ s in 𝓝[<] t, evs a k s t ω = 0 := by
  have h : ∀ᶠ s in 𝓝[<] t, ∀ j, ω.2 j ≤ k + t → ω.2 j ≤ k + s := by
    refine eventually_all.2 fun j => ?_
    rcases lt_or_gt_of_ne (hn j) with h | h
    · filter_upwards [(eventually_gt_nhds (by linarith : ω.2 j - k < t)).filter_mono nhdsWithin_le_nhds] with s hs _
      linarith
    · exact Eventually.of_forall fun _ h' => absurd h' (not_le.2 h)
  filter_upwards [h] with s hs
  exact Finset.sum_eq_zero fun j _ => if_neg fun h => absurd (hs j h.2) (not_le.2 h.1)
end evs

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

/-- the histories at which B can be read from C -/
def Goods (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) (γ : HB d J) : Prop :=
  γ ∈ Ts d J ∧ Off γ.1 ∧ ∀ k : Fin J, Conserves Link.fst Link.snd (C86.core b ε P hor d J c R₀ N h₂ k γ)

theorem goods_ae (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N) :
    ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, Goods b ε P hor d J c R₀ N h₂ γ := by
  have hc : ∀ k : Fin J, ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      Conserves Link.fst Link.snd (RQ.coreO b ε P hor d J c R₀ N h₂ k γ) := fun k =>
    RQ.H8bT (hk := k.isLt) (ρ := C86.noOrd d) (τ := C86.noVer b ε hor d) hD h (pairK h₂ hD hm k.isLt) C86.law_ac
  filter_upwards [ae_all_iff.mpr hc, RQ.law_ae b ε P hor d J c R₀ N, C86.law_ac.ae_le (tick_ae P d J)] with γ h1 h2 h3
  exact ⟨h2, h3, fun k => by have := h1 k; rwa [RQ.coreO_in h2] at this⟩

section reg
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC

theorem B_step {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (k : Fin J) (x : HI.Site d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ 1) (hh : t - s ≤ 1/2) :
    |(𝐐).B x k t γ - (𝐐).B x k s γ| ≤ ∑ e : Link d, 2 * (|evs (fun a => chO q 1 a e) k s t γ.1| + HR.varpi Cs (1/2) c.ν δ₀ R₀ (t - s)) := by
  let g : HI.Site d → ℝ := Pi.single x 1
  have g1 (y) : |g y| ≤ 1 := by
    simp only [g, Pi.single_apply]; split_ifs <;> simp
  let K := C86.core b ε P hor d J c R₀ N h₂ k γ
  have e1 := hγ.2.2 k g s t hs hst.le ht
  unfold C86P.defect at e1
  have e2 : (𝐐).B x k t γ - (𝐐).B x k s γ = ∑ e : Link d, (g e.snd - g e.fst) * (K.2 e t - K.2 e s) := by
    have : ∑ y, g y * (K.1 y t - K.1 y s) = K.1 x t - K.1 x s := by simp [g, Pi.single_apply]
    change K.1 x t - K.1 x s = _
    linarith
  rw [e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  refine mul_le_mul ((abs_sub _ _).trans (by linarith [g1 e.snd, g1 e.fst])) ?_ (abs_nonneg _) (by norm_num)
  rw [← C_core q h₂ hD k.isLt e t (hs.trans hst.le) ht γ, ← C_core q h₂ hD k.isLt e s hs (hst.le.trans ht) γ]
  change |wch P J c R₀ N q h₂ 1 e k t γ - wch P J c R₀ N q h₂ 1 e k s γ| ≤ _
  rw [wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 1 e s t hs hst.le γ hγ.1]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (corr_gap q h₂ hD h hm hloc h9 hν hδ hC k.isLt e 1 s t hs hst.le ht γ hγ.1).trans
    (modulus q h₂ hD h hm hloc h9 k.isLt e s t hs hst ht hh γ hγ.1)

/-- **right continuity** -/
theorem B_right {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (k : Fin J) (x : HI.Site d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Tendsto (fun u => (𝐐).B x k u γ) (𝓝[>] t) (𝓝 ((𝐐).B x k t γ)) := by
  have z : Tendsto (fun u : ℝ => u - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 (t - t)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (Set.mem_Ioi.mp hs)
  have v := (varpi_zero (Cs := Cs) (cs := 1/2) (ν := c.ν) (R₀ := R₀) (by norm_num) hν hδ hC).comp z
  have v2 : Tendsto (fun u => ∑ e : Link d, 2 * (0 + HR.varpi Cs (1/2) c.ν δ₀ R₀ (u - t))) (𝓝[>] t) (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Link d)) fun e _ => (tendsto_const_nhds (x := (0:ℝ))).add v |>.const_mul 2
    simpa using this
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ v2)
  have m1 : ∀ᶠ u in 𝓝[>] t, u < min 1 (t + 1/2) := (eventually_lt_nhds (lt_min h1 (by linarith))).filter_mono nhdsWithin_le_nhds
  filter_upwards [m1, self_mem_nhdsWithin, eventually_all.2 fun e : Link d => evs_zero_right (fun a => chO q 1 a e) k t γ.1] with u hu hut hz
  have hut' : t < u := hut
  have a := hu.trans_le (min_le_left _ _)
  have a' := hu.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine (B_step q h₂ hD h hm hloc h9 hν hδ hC hγ k x h0 hut' a.le (by linarith)).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun e _ => by rw [hz e, abs_zero]

/-- **left continuity where no event sits** -/
theorem B_left_at {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (k : Fin J) (x : HI.Site d) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hn : ∀ j, γ.1.2 j ≠ k + t) : Tendsto (fun s => (𝐐).B x k s γ) (𝓝[<] t) (𝓝 ((𝐐).B x k t γ)) := by
  have z : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => t - s) (𝓝 t) (𝓝 (t - t)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (Set.mem_Iio.mp hs)
  have v := (varpi_zero (Cs := Cs) (cs := 1/2) (ν := c.ν) (R₀ := R₀) (by norm_num) hν hδ hC).comp z
  have v2 : Tendsto (fun s => ∑ e : Link d, 2 * (0 + HR.varpi Cs (1/2) c.ν δ₀ R₀ (t - s))) (𝓝[<] t) (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Link d)) fun e _ => (tendsto_const_nhds (x := (0:ℝ))).add v |>.const_mul 2
    simpa using this
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ v2)
  have m1 : ∀ᶠ s in 𝓝[<] t, max 0 (t - 1/2) < s := (eventually_gt_nhds (max_lt h0 (by linarith))).filter_mono nhdsWithin_le_nhds
  filter_upwards [m1, self_mem_nhdsWithin, eventually_all.2 fun e : Link d => evs_zero_left (fun a => chO q 1 a e) k hn] with s hs hst hz
  have hst' : s < t := hst
  have a := (le_max_left _ _).trans_lt hs
  have a' := (le_max_right _ _).trans_lt hs
  rw [Real.dist_eq, abs_sub_comm]
  refine (B_step q h₂ hD h hm hloc h9 hν hδ hC hγ k x a.le hst' h1 (by linarith)).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun e _ => by rw [hz e, abs_zero]

/-- **B is a.s. continuous across the integer times**: the left limit at the
end of a cell is the value there. -/
theorem seam_at {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (k : Fin J) (x : HI.Site d) :
    Tendsto (fun s => (𝐐).B x k s γ) (𝓝[<] 1) (𝓝 ((𝐐).B x k 1 γ)) ∧ (𝐐).Bl x k 1 γ = (𝐐).B x k 1 γ := by
  have t := B_left_at q h₂ hD h hm hloc h9 hν hδ hC hγ k x one_pos le_rfl fun j => by
    have := hγ.2.1 j (k+1); push_cast at this; exact this
  exact ⟨t, t.limUnder_eq⟩

theorem seam : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, ∀ (k : Fin J) (x : HI.Site d),
    Tendsto (fun s => (𝐐).B x k s γ) (𝓝[<] 1) (𝓝 ((𝐐).B x k 1 γ)) ∧ (𝐐).Bl x k 1 γ = (𝐐).B x k 1 γ := by
  filter_upwards [goods_ae h₂ hD h hm] with γ hγ k x
  exact seam_at q h₂ hD h hm hloc h9 hν hδ hC hγ k x
end reg
end FH.K9
#print axioms FH.K9.tick_ae
#print axioms FH.K9.B_right
#print axioms FH.K9.seam
