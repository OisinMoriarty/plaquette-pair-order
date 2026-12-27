/-
K8_Edge. The edge bins of T4: J ∣ m, and the density time `pt` of the bin leaves the unit cell of the bin. The current on
these bins can be dropped, for all channels, bonds and cells at once:
  cnt, vs, Se        number of events within δ of an integer; sup of ϖ on (0,δ]; Se = 2 cnt + vs
  edge_inc           |increment of a current| ≤ Se δ on an interval in the first or last δ of a cell, at retained histories
  Se_sq              ∫ Se(J/m)² → 0 under the law; `Se_int` integrability
  Se_one             the same along δ = J/m, m → ∞, also for the first power
  Edge, edge_zone    both ends of an edge bin lie in such a zone with δ = J/m
  inner_pt           for the other bins pt is the unwrapped time, in [n, n+1)
  edge_up, edge_down for one sign the edge bins of a cell are consecutive
  edge_run           a run of edge bins in one cell: |increment over the run| ≤ Se (J/m), for m large
-/
import FH.K9_Clamp
import FH.V84K_Field
open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT FH.V84S
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.W13.Phys (nE int_four)

/-! ### events near the integers -/
def cnt {d : ℕ} (δ : ℝ) (ω : Hs d) : ℝ := ∑ j, if ∃ n : ℕ, |ω.2 j - n| ≤ δ then 1 else 0

theorem cnt_nn {d : ℕ} (δ : ℝ) (ω : Hs d) : 0 ≤ cnt δ ω := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
theorem cnt_le {d : ℕ} (δ : ℝ) (ω : Hs d) : cnt δ ω ≤ nE ω := by
  unfold cnt
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => by split_ifs <;> norm_num).trans ?_
  simp [nE]

theorem cnt_meas {d : ℕ} [NeZero d] (δ : ℝ) : Measurable (cnt (d := d) δ) := by
  refine PD.hs_meas fun c => ?_
  change Measurable fun u : Fin c.1 → ℝ => ∑ j : Fin c.1, if ∃ n : ℕ, |u j - n| ≤ δ then (1:ℝ) else 0
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply j).sub_const _)) measurable_const

theorem cnt_zero {d : ℕ} {ω : Hs d} (h : K9.Off ω) : ∀ᶠ δ in 𝓝 (0:ℝ), cnt δ ω = 0 := by
  have one (j) : ∀ᶠ δ in 𝓝 (0:ℝ), ¬ ∃ n : ℕ, |ω.2 j - n| ≤ δ := by
    have hc : IsClosed (Set.range ((↑) : ℕ → ℝ)) := Nat.isClosedEmbedding_coe_real.isClosed_range
    have hn : ω.2 j ∉ Set.range ((↑) : ℕ → ℝ) := by rintro ⟨n,e⟩; exact h j n e.symm
    have p := (hc.notMem_iff_infDist_pos ⟨_,0,rfl⟩).1 hn
    filter_upwards [gt_mem_nhds p] with δ hδ
    rintro ⟨n,hn⟩
    have := Metric.infDist_le_dist_of_mem (x := ω.2 j) (Set.mem_range_self (f := ((↑) : ℕ → ℝ)) n)
    rw [Real.dist_eq] at this
    linarith
  filter_upwards [eventually_all.2 one] with δ hδ
  exact Finset.sum_eq_zero fun j _ => if_neg (hδ j)

/-- the events in a zone at either end of a cell -/
theorem evs_cnt {d : ℕ} [NeZero d] (i : Link d) (κ : ℕ) {s t δ : ℝ} (h0 : 0 ≤ s) (h1 : t ≤ 1) (hz : t ≤ δ ∨ 1 - δ ≤ s) (ω : Hs d) :
    evs (onLink i) κ s t ω ≤ cnt δ ω := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : (κ:ℝ) + s < ω.2 j ∧ ω.2 j ≤ κ + t
  · have w : ∃ n : ℕ, |ω.2 j - n| ≤ δ := by
      rcases hz with hz | hz
      · exact ⟨κ, abs_le.2 ⟨by linarith [h.1,h.2], by linarith [h.2]⟩⟩
      · exact ⟨κ+1, abs_le.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.1,h.2]⟩⟩
    rw [if_pos h, if_pos w]
    unfold onLink; split
    · split_ifs <;> norm_num
    · norm_num
  · rw [if_neg h]; split_ifs <;> norm_num

/-! ### the modulus -/
def vs (Cs ν δ₀ R₀ δ : ℝ) : ℝ := sSup ((fun h => |HR.varpi Cs (1/2) ν δ₀ R₀ h|) '' Set.Ioc 0 δ)

theorem vs_nn (Cs ν δ₀ R₀ δ : ℝ) : 0 ≤ vs Cs ν δ₀ R₀ δ := Real.sSup_nonneg (by rintro _ ⟨h,_,rfl⟩; exact abs_nonneg _)

section modulus
variable {Cs ν δ₀ R₀ : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hν hδ hC
theorem vs_small {η : ℝ} (hη : 0 < η) : ∀ᶠ δ in 𝓝[>] (0:ℝ), vs Cs ν δ₀ R₀ δ ≤ η ∧
    ∀ h, 0 < h → h ≤ δ → |HR.varpi Cs (1/2) ν δ₀ R₀ h| ≤ vs Cs ν δ₀ R₀ δ := by
  have v := (varpi_zero (Cs := Cs) (cs := 1/2) (ν := ν) (R₀ := R₀) (by norm_num) hν hδ hC).abs
  rw [abs_zero] at v
  obtain ⟨a,a0,ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (v.eventually (ge_mem_nhds hη))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < a from a0)] with δ hδ'
  have b (h) (h0 : 0 < h) (h1 : h ≤ δ) : |HR.varpi Cs (1/2) ν δ₀ R₀ h| ≤ η := ha ⟨h0,h1.trans hδ'.2⟩
  refine ⟨Real.sSup_le (by rintro _ ⟨h,h1,rfl⟩; exact b h h1.1 h1.2) hη.le, fun h h0 h1 => ?_⟩
  exact le_csSup ⟨η, by rintro _ ⟨h,h1,rfl⟩; exact b h h1.1 h1.2⟩ ⟨h,⟨h0,h1⟩,rfl⟩

theorem vs_lim : Tendsto (vs Cs ν δ₀ R₀) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [vs_small hν hδ hC (R₀ := R₀) (half_pos he)] with δ h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vs_nn ..)]
  linarith [h.1]
end modulus

/-! ### the bound -/
/-- bound of all current increments in the zones of width δ -/
def Se {d J : ℕ} [NeZero d] [NeZero J] (Cs ν δ₀ R₀ δ : ℝ) (γ : HB d J) : ℝ := 2 * cnt δ γ.1 + vs Cs ν δ₀ R₀ δ

theorem Se_nn {d J : ℕ} [NeZero d] [NeZero J] (Cs ν δ₀ R₀ δ : ℝ) (γ : HB d J) : 0 ≤ Se Cs ν δ₀ R₀ δ γ :=
  add_nonneg (mul_nonneg two_pos.le (cnt_nn _ _)) (vs_nn ..)
theorem Se_meas {d J : ℕ} [NeZero d] [NeZero J] (Cs ν δ₀ R₀ δ : ℝ) : Measurable (Se (d := d) (J := J) Cs ν δ₀ R₀ δ) :=
  (((cnt_meas δ).comp measurable_subtype_coe).const_mul 2).add_const _

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

theorem edge_inc (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N)
    (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
    (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ γ ∈ Ts d J, ∀ (ch : Fin 3) (e : Link d), ∀ κ < J, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (t ≤ δ ∨ 1 - δ ≤ s) →
      |wch P J c R₀ N q h₂ ch e κ t γ - wch P J c R₀ N q h₂ ch e κ s γ| ≤ Se Cs c.ν δ₀ R₀ δ γ := by
  filter_upwards [vs_small hν hδ hC (R₀ := R₀) one_pos, Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with δ hv hδ' γ hγ ch e κ hκ s t hs hst ht hz
  rcases hst.eq_or_lt with rfl | hst'
  · rw [sub_self, abs_zero]; exact Se_nn ..
  have hl : t - s ≤ δ := by rcases hz with hz | hz <;> linarith
  rw [wch_inc q h₂ hD h hm hloc h9 hν hδ hC κ ch e s t hs hst γ hγ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (evs_abs (fun x => chO_le q ch x e) κ s t γ.1).trans
      (mul_le_mul_of_nonneg_left (evs_cnt e κ hs ht hz γ.1) two_pos.le)
  · exact ((corr_gap q h₂ hD h hm hloc h9 hν hδ hC hκ e ch s t hs hst ht γ hγ).trans
      (modulus q h₂ hD h hm hloc h9 hκ e s t hs hst' ht (hl.trans hδ'.2) γ hγ)).trans
      ((le_abs_self _).trans (hv.2 _ (sub_pos.2 hst') hl))

/-! ### the mean square -/
section mean
variable {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the law is at most a multiple of the free measure -/
theorem law_dom (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) :
    ∃ K : ℝ, Interface.law b ε P hor d J c R₀ N ≤ ENNReal.ofReal K • muB P J 0 ∅ := by
  obtain ⟨Φ, -, ⟨m, hM⟩, hE⟩ := hT
  refine ⟨Real.exp m / Interface.Zeff b ε P hor d J c R₀ N, ?_⟩
  unfold Interface.law
  rw [← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [RQ.Tq_ae P d J] with γ hγ
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le)
  have e : (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ =
      Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
    have h1 := FH.V84Z.zero_WJ b ε P hor d J c R₀ r ρ τ N γ
    have h2 : Jet.zeroProbe (FH.V84Z.bareJ d J r ρ γ) = 0 := by
      unfold FH.V84Z.bareJ
      rw [map_add, map_sum, zero_linear, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [FH.V84Z.logJ, map_sub, map_add, map_mul, map_pow, zero_linear]; norm_num
    rw [← h1]; unfold FH.V84Z.WJ; rw [map_add, h2, zero_add]
  rw [e, hE γ hγ]
  exact (Complex.re_le_norm _).trans ((FH.V84Z.zero_le_mass _).trans (hM γ))

/-- fourth powers of the number of events are integrable under the law -/
theorem law_four (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d) (hτ : 0 ≤ P.τ)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) (K a : ℝ) :
    Integrable (fun γ : HB d J => K * (a * (1 + nE γ.1))^4) (Interface.law b ε P hor d J c R₀ N) := by
  obtain ⟨C,hC⟩ := law_dom hT hD h₂ hZ
  exact ((int_four hτ K a).smul_measure ENNReal.ofReal_ne_top).mono_measure hC

theorem Se_le (Cs ν δ₀ R₀ δ : ℝ) (γ : HB d J) : (Se Cs ν δ₀ R₀ δ γ)^2 ≤ (1 + vs Cs ν δ₀ R₀ δ)^2 * (2 * (1 + (nE γ.1:ℝ)))^4 := by
  have a := cnt_le δ γ.1
  have a0 := cnt_nn δ γ.1
  have v := vs_nn Cs ν δ₀ R₀ δ
  have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  have h : Se Cs ν δ₀ R₀ δ γ ≤ (1 + vs Cs ν δ₀ R₀ δ) * (2 * (1 + (nE γ.1:ℝ))) := by
    unfold Se; nlinarith [mul_nonneg v n0]
  have g : (1:ℝ) ≤ 2 * (1 + (nE γ.1:ℝ)) := by linarith
  calc _ ≤ ((1 + vs Cs ν δ₀ R₀ δ) * (2 * (1 + (nE γ.1:ℝ))))^2 := pow_le_pow_left₀ (Se_nn ..) h 2
    _ = (1 + vs Cs ν δ₀ R₀ δ)^2 * (2 * (1 + (nE γ.1:ℝ)))^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g (by norm_num)) (sq_nonneg _)

theorem Se_int (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d) (hτ : 0 ≤ P.τ)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) (Cs ν δ₀ R δ : ℝ) :
    Integrable (fun γ : HB d J => (Se Cs ν δ₀ R δ γ)^2) (Interface.law b ε P hor d J c R₀ N) :=
  (law_four hT hD h₂ hτ hZ _ _).mono' ((Se_meas ..).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun γ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Se_le ..)

/-- **the edge zones carry no current in the limit** -/
theorem Se_sq (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d) (hτ : 0 ≤ P.τ)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) {Cs ν δ₀ R : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) :
    Tendsto (fun δ => ∫ γ : HB d J, (Se Cs ν δ₀ R δ γ)^2 ∂Interface.law b ε P hor d J c R₀ N) (𝓝[>] 0) (𝓝 0) := by
  have v := vs_lim (R₀ := R) hν hδ hC
  have := tendsto_integral_filter_of_dominated_convergence (μ := Interface.law b ε P hor d J c R₀ N) (l := 𝓝[>] (0:ℝ))
    (F := fun δ (γ : HB d J) => (Se Cs ν δ₀ R δ γ)^2) (f := fun _ => 0) (fun γ => 4 * (2 * (1 + (nE γ.1:ℝ)))^4)
    (Eventually.of_forall fun δ => ((Se_meas ..).pow_const 2).aestronglyMeasurable) ?_ (law_four hT hD h₂ hτ hZ _ _) ?_
  · simpa using this
  · filter_upwards [v.eventually (ge_mem_nhds one_pos)] with δ h
    refine ae_of_all _ fun γ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Se_le ..).trans (mul_le_mul_of_nonneg_right (by nlinarith [vs_nn Cs ν δ₀ R δ]) (by positivity))
  · filter_upwards [C86.law_ac.ae_le (K9.tick_ae P d J)] with γ hγ
    have a : Tendsto (fun δ => Se Cs ν δ₀ R δ γ) (𝓝[>] 0) (𝓝 0) := by
      refine v.congr' ?_
      filter_upwards [(cnt_zero hγ).filter_mono nhdsWithin_le_nhds] with δ h
      unfold Se; rw [h, mul_zero, zero_add]
    simpa using a.pow 2

theorem to_zero (J : ℕ) [NeZero J] : Tendsto (fun m : ℕ => (J:ℝ)/m) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
  ⟨tendsto_const_div_atTop_nhds_zero_nat _, by
    filter_upwards [eventually_gt_atTop 0] with m h0
    have j : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
    have k : (0:ℝ) < m := by exact_mod_cast h0
    exact div_pos j k⟩

/-- the first power: integrable, and the mean tends to 0 -/
theorem Se_one (hT : V84KF.TameT b ε P hor d J c R₀ N r ρ τ) (hD : D.Good) (h₂ : 2 ≤ d) (hτ : 0 ≤ P.τ)
    (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N) (hP : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    {Cs ν δ₀ R : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) :
    (∀ δ, Integrable (fun γ : HB d J => Se Cs ν δ₀ R δ γ) (Interface.law b ε P hor d J c R₀ N)) ∧
    Tendsto (fun m : ℕ => ∫ γ : HB d J, (Se Cs ν δ₀ R (J/m) γ)^2 ∂Interface.law b ε P hor d J c R₀ N) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => ∫ γ : HB d J, Se Cs ν δ₀ R (J/m) γ ∂Interface.law b ε P hor d J c R₀ N) atTop (𝓝 0) := by
  have L (δ) : Integrable (fun γ : HB d J => Se Cs ν δ₀ R δ γ) (Interface.law b ε P hor d J c R₀ N) :=
    ((Se_int hT hD h₂ hτ hZ Cs ν δ₀ R δ).add (integrable_const (1:ℝ))).mono' (Se_meas ..).aestronglyMeasurable
      (ae_of_all _ fun γ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Se_nn ..)]
        change _ ≤ (Se Cs ν δ₀ R δ γ)^2 + 1
        nlinarith [sq_nonneg (Se Cs ν δ₀ R δ γ - 1), Se_nn Cs ν δ₀ R δ γ])
  have q := (Se_sq hT hD h₂ hτ hZ (R := R) hν hδ hC).comp (to_zero J)
  refine ⟨L, q, ?_⟩
  have q' := q.sqrt
  rw [Real.sqrt_zero] at q'
  refine squeeze_zero (fun m => integral_nonneg fun γ => Se_nn ..) (fun m => Real.le_sqrt_of_sq_le ?_) q'
  have i1 := L (J/m)
  have i2 := Se_int hT hD h₂ hτ hZ Cs ν δ₀ R (J/m)
  set a := ∫ γ : HB d J, Se Cs ν δ₀ R (J/m) γ ∂Interface.law b ε P hor d J c R₀ N with ha
  have v : 0 ≤ ∫ γ : HB d J, ((Se Cs ν δ₀ R (J/m) γ)^2 - 2 * a * Se Cs ν δ₀ R (J/m) γ + a^2) ∂Interface.law b ε P hor d J c R₀ N :=
    integral_nonneg fun γ => by
      change (0:ℝ) ≤ _
      nlinarith [sq_nonneg (Se Cs ν δ₀ R (J/m) γ - a)]
  have e1 := integral_add (i2.sub (i1.const_mul (2*a))) (integrable_const (a^2))
  have e2 := integral_sub i2 (i1.const_mul (2*a))
  simp only [Pi.sub_apply] at e1
  rw [e1, e2, integral_const_mul, ← ha, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at v
  change a^2 ≤ ∫ γ : HB d J, (Se Cs ν δ₀ R (J/m) γ)^2 ∂Interface.law b ε P hor d J c R₀ N
  linarith
end mean

/-! ### edge bins -/
/-- the unwrapped density time leaves [n, n+1), n the cell of the bin -/
def Edge (J m : ℕ) (cc : ℝ) (r : Bool) (k : ℕ) : Prop :=
  K9.rawk J m cc r k < K9.ucell J m k ∨ (K9.ucell J m k : ℝ) + 1 ≤ K9.rawk J m cc r k

section bins
variable {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) (hd : J ∣ m)
include hJ hm hd

theorem inner_pt {cc : ℝ} {r : Bool} {k : ℕ} (hk : k < m^2) (h : ¬ Edge J m cc r k) :
    FH.V84S.pt J m cc r k = K9.rawk J m cc r k ∧ (K9.ucell J m k : ℝ) ≤ FH.V84S.pt J m cc r k ∧ FH.V84S.pt J m cc r k < K9.ucell J m k + 1 := by
  obtain ⟨h1,h2⟩ := not_or.1 h
  have h1 := not_lt.1 h1
  have h2 := not_le.1 h2
  have n1 : (K9.ucell J m k : ℝ) + 1 ≤ J := by exact_mod_cast K9.ucell_lt hJ hm hd hk
  have e : FH.V84S.pt J m cc r k = K9.rawk J m cc r k :=
    FH.V84T.wrap_self ((Nat.cast_nonneg _).trans h1) (h2.trans_le n1)
  rw [e]; exact ⟨rfl,h1,h2⟩

/-- both ends of an edge bin, seen from its cell, lie in the first or last J/m; the right end by divisibility -/
theorem edge_zone {cc : ℝ} (hc : 1 ≤ cc) {r : Bool} {k : ℕ} (h : Edge J m cc r k) :
    0 ≤ lft J (m^2) k - K9.ucell J m k ∧ lft J (m^2) k - K9.ucell J m k ≤ lft J (m^2) (k+1) - K9.ucell J m k ∧
      lft J (m^2) (k+1) - K9.ucell J m k ≤ 1 ∧
      ((r = false ∧ lft J (m^2) (k+1) - K9.ucell J m k ≤ J/m) ∨ (r = true ∧ 1 - J/m ≤ lft J (m^2) k - K9.ucell J m k)) := by
  obtain ⟨a,a'⟩ := K9.bin_cell hJ hm hd k
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have p2 : (0:ℝ) < (J:ℝ)/(m^2:ℕ) := by positivity
  have p1 : (J:ℝ)/(m*cc) ≤ J/m := div_le_div_of_nonneg_left J0.le m0 (le_mul_of_one_le_right m0.le hc)
  have p0 : (0:ℝ) < (J:ℝ)/(m*cc) := by positivity
  have e : lft J (m^2) (k+1) = lft J (m^2) k + (J:ℝ)/(m^2:ℕ) := by unfold lft; push_cast; ring
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  unfold Edge K9.rawk at h
  rcases h with h | h
  · left
    cases r
    swap
    · simp only [FH.V84S.sgn, if_true] at h; linarith
    refine ⟨rfl, ?_⟩
    have h3 : lft J (m^2) k < K9.ucell J m k + J/m := by
      simp only [FH.V84S.sgn, Bool.false_eq_true, if_false] at h; linarith
    obtain ⟨u,rfl⟩ := hd
    have u0 : (0:ℝ) < u := by
      have : 0 < u := Nat.pos_of_mul_pos_left hm
      exact_mod_cast this
    generalize K9.ucell J (J*u) k = n at *
    have w : lft J ((J*u)^2) k = k / (J*u^2) := by unfold lft; push_cast; field_simp
    have w' : (J:ℝ)/((J*u)^2:ℕ) = 1/(J*u^2) := by push_cast; field_simp
    have w'' : (J:ℝ)/((J*u:ℕ):ℝ) = (J*u)/(J*u^2) := by push_cast; field_simp
    have q : (0:ℝ) < J*u^2 := by positivity
    rw [w, w'', ← sub_lt_iff_lt_add', div_sub' q.ne', div_lt_div_iff_of_pos_right q] at h3
    rw [e, w, w', w'', ← add_div, div_sub' q.ne', div_le_div_iff_of_pos_right q]
    have h4 : (k:ℝ) < J*u^2*n + J*u := by linarith
    have h5 : k + 1 ≤ J*u^2*n + J*u := by exact_mod_cast h4
    have h6 : (k:ℝ) + 1 ≤ J*u^2*n + J*u := by exact_mod_cast h5
    linarith
  · right
    cases r
    · simp only [FH.V84S.sgn, Bool.false_eq_true, if_false] at h; linarith
    · refine ⟨rfl, ?_⟩
      simp only [FH.V84S.sgn, if_true] at h; linarith

/-- sign +: the edge bins are the last ones of their cell -/
theorem edge_up {cc : ℝ} (hc : 1 ≤ cc) {k l : ℕ} (hkl : k ≤ l) (hn : K9.ucell J m k = K9.ucell J m l) (h : Edge J m cc true k) :
    Edge J m cc true l := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have p0 : (0:ℝ) < (J:ℝ)/(m*cc) := by positivity
  obtain ⟨a,a'⟩ := K9.bin_cell hJ hm hd k
  have mo : lft J (m^2) k ≤ lft J (m^2) l := by unfold lft; gcongr
  unfold Edge K9.rawk at *
  simp only [FH.V84S.sgn, if_true] at *
  right
  rcases h with h | h
  · linarith
  · rw [← hn]; linarith

/-- sign −: the edge bins are the first ones of their cell -/
theorem edge_down {cc : ℝ} (hc : 1 ≤ cc) {k l : ℕ} (hkl : k ≤ l) (hn : K9.ucell J m k = K9.ucell J m l) (h : Edge J m cc false l) :
    Edge J m cc false k := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have p0 : (0:ℝ) < (J:ℝ)/(m*cc) := by positivity
  have p2 : (0:ℝ) < (J:ℝ)/(m^2:ℕ) := by positivity
  obtain ⟨a,a'⟩ := K9.bin_cell hJ hm hd l
  have mo : lft J (m^2) k ≤ lft J (m^2) l := by unfold lft; gcongr
  unfold Edge K9.rawk at *
  simp only [FH.V84S.sgn, Bool.false_eq_true, if_false] at *
  left
  rcases h with h | h
  · rw [hn]; linarith
  · linarith
end bins

/-! ### together -/
/-- **The current on consecutive edge bins**, at δ = J/m: for a nonempty run k..l of bins of one cell, all edge bins of one sign,
the increment from the left end of k to the right end of l is at most `Se (J/m)`. -/
theorem edge_run (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N)
    (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
    (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) :
    ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ γ ∈ Ts d J, ∀ (ch : Fin 3) (e : Link d) (cc : ℝ), 1 ≤ cc → ∀ (r : Bool) (k l : ℕ), k ≤ l → l < m^2 →
      K9.ucell J m k = K9.ucell J m l → Edge J m cc r k → Edge J m cc r l →
      |wch P J c R₀ N q h₂ ch e (K9.ucell J m k) (lft J (m^2) (l+1) - K9.ucell J m k) γ -
        wch P J c R₀ N q h₂ ch e (K9.ucell J m k) (lft J (m^2) k - K9.ucell J m k) γ| ≤ Se Cs c.ν δ₀ R₀ (J/m) γ := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have t := to_zero J
  have t2 := (tendsto_const_div_atTop_nhds_zero_nat (J:ℝ)).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [t.eventually (edge_inc q h₂ hD h hm hloc h9 hν hδ hC), t2, eventually_gt_atTop 0] with m H hs m0 hd γ hγ ch e cc hcc r k l hkl hl hn ek el
  obtain ⟨a1,a2,a3,a4⟩ := edge_zone hJ m0 hd hcc ek
  obtain ⟨b1,b2,b3,b4⟩ := edge_zone hJ m0 hd hcc el
  rw [← hn] at b1 b2 b3 b4
  have mo : lft J (m^2) k ≤ lft J (m^2) l := by unfold lft; gcongr
  refine H γ hγ ch e _ (K9.ucell_lt hJ m0 hd (hkl.trans_lt hl)) _ _ a1 (by linarith) b3 ?_
  rcases b4 with ⟨x,y⟩ | ⟨x,_⟩
  · exact .inl y
  · rcases a4 with ⟨x',_⟩ | ⟨_,y⟩
    · rw [x] at x'; cases x'
    · exact .inr y
end FH.K8
#print axioms FH.K8.edge_inc
#print axioms FH.K8.Se_int
#print axioms FH.K8.Se_sq
#print axioms FH.K8.inner_pt
#print axioms FH.K8.edge_run
#print axioms FH.K8.Se_one
