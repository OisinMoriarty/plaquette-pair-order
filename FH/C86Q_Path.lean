/-
C86Q_Path. The concrete path `HR.Path d` over group A of H.13 (modules W13_*, W13L_*)'s positive law, and the
clauses of `FH.Q84.Law` which use no comparison with the exact trace:
probability, measurability, valid increments, counts, left limits, H.8(b)
and the modulus of H.9.

The unit cell k is a cell of the original torus stage, not of a chart.
The fields `jet` and `stage` of `HR.Path` are not used by `Q84.Law`; they are
set to 0 here and carry no information.
-/
import FH.C86Q_Windows
import FH.Q84_Assembly
import FH.W13_Coord

open MeasureTheory Filter FH.C Topology
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86P.Physical (Earlier Lists)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-! ### sums over the events of a history -/

/-- sum of a over the events in (k+s, k+t] -/
def evs (a : Ac d → ℝ) (k : ℕ) (s t : ℝ) (ω : Hs d) : ℝ :=
  ∑ j, if (k:ℝ) + s < ω.2 j ∧ ω.2 j ≤ k + t then a (ω.1.2.2 j) else 0

omit [NeZero d] in
theorem evs_nn {a : Ac d → ℝ} (h : ∀ x, 0 ≤ a x) (k : ℕ) (s t : ℝ) (ω : Hs d) : 0 ≤ evs a k s t ω :=
  Finset.sum_nonneg fun j _ => by split <;> [exact h _; exact le_rfl]

omit [NeZero d] in
theorem evs_inc (a : Ac d → ℝ) (k : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (ω : Hs d) :
    evs a k 0 t ω - evs a k 0 s ω = evs a k s t ω := by
  unfold evs
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a1 : (k:ℝ) + 0 < ω.2 j <;> by_cases a2 : ω.2 j ≤ k + t <;> by_cases a3 : ω.2 j ≤ k + s
  all_goals (try have a4 := not_le.mp a3)
  all_goals (try have a5 := not_lt.mpr a3)
  all_goals simp only [a1, a2, a3, true_and, and_true, false_and, and_false, if_true, if_false, sub_self, sub_zero]
  all_goals first
    | rfl
    | (exfalso; linarith [not_lt.mp a1])
    | (rw [if_neg (by intro h; exact absurd h (not_lt.mpr a3))])
    | (rw [if_pos (by linarith)])
    | (exfalso; linarith)
    | (rw [if_neg (by intro h; linarith [not_lt.mp a1])])
    | skip

omit [NeZero d] in
theorem evs_abs {a e : Ac d → ℝ} {B : ℝ} (h : ∀ x, |a x| ≤ B * e x) (k : ℕ) (s t : ℝ) (ω : Hs d) :
    |evs a k s t ω| ≤ B * evs e k s t ω := by
  unfold evs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact h _
  · simp

theorem evs_meas (a : Ac d → ℝ) (k : ℕ) (s t : ℝ) : Measurable (evs a k s t) := by
  refine PD.hs_meas fun c => ?_
  change Measurable fun u : Fin c.1 → ℝ => ∑ j : Fin c.1, if (k:ℝ) + s < u j ∧ u j ≤ k + t then a (c.2.2 j) else 0
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter (measurableSet_le (measurable_pi_apply j) measurable_const)

omit [NeZero d] in
theorem evs_left (a : Ac d → ℝ) (k : ℕ) (t : ℝ) (ω : Hs d) : ∃ l, Tendsto (fun s => evs a k 0 s ω) (𝓝[<] t) (𝓝 l) := by
  refine ⟨∑ j, if (k:ℝ) + 0 < ω.2 j ∧ ω.2 j < k + t then a (ω.1.2.2 j) else 0, tendsto_finset_sum _ fun j _ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases h : ω.2 j < k + t
  · have : ∀ᶠ s in 𝓝[<] t, ω.2 j - k < s := (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [this] with s hs
    simp only [h, and_true, show ω.2 j ≤ k + s by linarith]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : ¬ ω.2 j ≤ k + s := by have := Set.mem_Iio.mp hs; linarith [not_lt.mp h]
    simp only [h, this, and_false]

/-! ### the path -/

variable (P J c R₀ N) in
/-- W in the channel ch, from the start of the cell -/
def wch (ch : Fin 3) (i : Link d) (k : ℕ) (t : ℝ) (γ : HB d J) : ℝ :=
  evs (fun a => chO q ch a i) k 0 t γ.1 + corr P J c R₀ N q h₂ k 0 t ch i γ

variable (b ε P hor d J c R₀ N) in
/-- One path law per parameter point. No field f and no offset occurs. -/
def path : HR.Path d where
  Ω := HB d J
  ℙ := Interface.law b ε P hor d J c R₀ N
  J := J
  K i k t γ := evs (onLink i) k 0 t γ.1
  A := wch P J c R₀ N q h₂ 0
  C := wch P J c R₀ N q h₂ 1
  Dl i k t γ := var (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) t
  B x k t γ := (C86.core b ε P hor d J c R₀ N h₂ k γ).1 x t
  Bl x k t γ := limUnder (𝓝[<] t) fun s => (C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s
  jet _ := 0
  stage _ := 0

local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

theorem clock {β : ℝ} {n : ℕ} (hβ : β = D.τ * (2 * d * n)) (hJ : J = 2 * d * n) : β = D.τ * ((𝐐).J : ℝ) := by
  change β = D.τ * (J:ℝ)
  rw [hJ, hβ]; push_cast; ring

theorem count_nn (i : Link d) (k : ℕ) (γ : HB d J) : 0 ≤ (𝐐).inc (𝐐).K i k 0 1 γ := by
  change 0 ≤ evs (onLink i) k 0 1 γ.1 - evs (onLink i) k 0 0 γ.1
  rw [evs_inc _ k le_rfl zero_le_one]
  exact evs_nn (onLink_nn i) _ _ _ _

/-- C is the current of `FH.C86.core` at every history and time of the cell. -/
theorem C_core (hD : D.Good) {k : ℕ} (hk : k < J) (e : Link d) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (γ : HB d J) :
    (𝐐).C e k t γ = (C86.core b ε P hor d J c R₀ N h₂ k γ).2 e t := by
  change _ + corr P J c R₀ N q h₂ k 0 t 1 e γ = (Physical.frame γ.1 k).2 e t + _
  rw [← corr_z q h₂ hD hk h0 h1 e γ]
  congr 1
  simp only [evs, Physical.frame, add_zero]
  rfl

omit [NeZero J] in
theorem probes_mono {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ}
    {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B B' : ℝ} (h : Interface.Probes b ε hor d J r ρ τ B) (hB : B ≤ B') :
    Interface.Probes b ε hor d J r ρ τ B' :=
  ⟨h.one.trans hB, fun k I a h1 h2 => (h.read k I a h1 h2).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg a)), h.readm,
    fun s a => (h.ord s a).trans hB, h.ordm,
    fun s v => (h.vert s v).trans (mul_le_mul_of_nonneg_right hB (by positivity)), h.vertm⟩

/-- `time` of `Q84.Law`. -/
theorem time_law (hD : D.Good) (h : Earlier b ε P hor d J c R₀ A N) (hm : AllMoments b ε P hor d J c R₀ N)
    {k : ℕ} (hk : k < J) : Q84M.TimeInput (𝐐) k :=
  C86.time_input hD h₂ hk h
    (C86.pair_moments hD h₂ hk fun r ρ τ hp => hm r ρ τ (probes_mono hp (by norm_num)))
    (Q := 𝐐) (fun γ => γ) (Measure.QuasiMeasurePreserving.id _)
    (Eventually.of_forall fun _ _ _ _ _ => rfl)
    (Eventually.of_forall fun γ e t h0 h1 => C_core q h₂ hD hk e t h0 h1 γ)

/-! ### measurability -/

/-- the clause `meas` of group A of H.13 (modules W13_*, W13L_*)'s `PotReg`, for normalized families -/
def AllMeasured (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → Measured b ε hor d P J c R₀ N r ρ τ

theorem on_meas {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : Measured b ε hor d P J c R₀ N r ρ τ) (X : Finset (pmC d J P hor).Cell) :
    Jet.Coord fun γ : HB d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).on X γ ∅ := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  haveI := Fintype.ofFinite (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι
  unfold PotJ.on PotJ.read
  refine Jet.Coord.tsum fun a => ?_
  by_cases hd : Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) X
  · simpa only [if_pos hd] using Jet.Coord.const 0
  · simpa only [if_neg hd] using h a

theorem corr_meas (hD : D.Good) (hs : AllMeasured b ε P hor d J c R₀ N) (k : ℕ) {s t : ℝ} (hst : s ≤ t) (ch : Fin 3) (i : Link d) :
    Measurable (corr P J c R₀ N q h₂ k s t ch i) := by
  let x : ℕ → ℝ := fun m => if m = 0 then s else t
  have h := on_meas (hs _ _ _ (vary_probes q h₂ hD k 1 x (by intro m hm; interval_cases m; simpa [x] using hst) i)) Finset.univ
  have e (γ : HB d J) := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (wins_carry q h₂ (Wins.vary 1 x i) k (0,ch))
      (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
  have e' : corr P J c R₀ N q h₂ k s t ch i = fun γ => (((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary 1 x i).O q h₂ k)
      ((Wins.vary 1 x i).V q h₂ k) N).on Finset.univ γ ∅) (one ((0 : Fin 1),ch))).im := by
    funext γ
    have a := e γ
    rw [← on_fibre] at a
    rw [show (((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary 1 x i).O q h₂ k)
      ((Wins.vary 1 x i).V q h₂ k) N).on Finset.univ γ ∅) (one ((0 : Fin 1),ch))) = _ from a]
    rw [Complex.I_mul_im, Complex.ofReal_re]
    rfl
  rw [e']
  exact Complex.measurable_im.comp (h _)

/-! ### the clauses which use H9 -/

section reg
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : Earlier b ε P hor d J c R₀ A N) (hm : AllMoments b ε P hor d J c R₀ N)
  (hloc : Located b ε hor d q h₂ P J c R₀ N) (h9 : H9w b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

include hD h hm hloc h9 in
theorem short' {k : ℕ} (hk : k < J) (i : Link d) (γ : HB d J) :
    Short (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (HR.varpi Cs (1/2) c.ν δ₀ R₀) :=
  short q h₂ hD h.regular (C86.lists h) hm hloc h9 hk i γ

include hD h hm hloc h9 in
/-- `modulus` of `Q84.Law`, at every history. -/
theorem modulus {k : ℕ} (hk : k < J) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) (γ : HB d J) :
    (𝐐).inc (𝐐).Dl i k s t γ ≤ HR.varpi Cs (1/2) c.ν δ₀ R₀ (t - s) :=
  (short' q h₂ hD h hm hloc h9 hk i γ).upper hs hst ht hh

include hD h hm hloc h9 hν hδ hC

theorem corr_gap {k : ℕ} (hk : k < J) (i : Link d) (ch : Fin 3) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (γ : HB d J) :
    |corr P J c R₀ N q h₂ k s t ch i γ| ≤ (𝐐).inc (𝐐).Dl i k s t γ := by
  have a := (short' q h₂ hD h hm hloc h9 hk i γ).lower (varpi_zero (by norm_num) hν hδ hC) hs hst ht
  have e := corr_add q h₂ h.regular (C86.lists h) hm hD k hs hst ch i γ
  have e' := Finset.single_le_sum (f := fun ch => |corr P J c R₀ N q h₂ k 0 t ch i γ - corr P J c R₀ N q h₂ k 0 s ch i γ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ch)
  rw [show corr P J c R₀ N q h₂ k s t ch i γ = corr P J c R₀ N q h₂ k 0 t ch i γ - corr P J c R₀ N q h₂ k 0 s ch i γ by rw [e]; ring]
  exact e'.trans a

theorem Dl_nn {k : ℕ} (hk : k < J) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (γ : HB d J) :
    0 ≤ (𝐐).inc (𝐐).Dl i k s t γ :=
  (abs_nonneg _).trans (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 0 s t hs hst ht γ)

theorem wch_inc (k : ℕ) (ch : Fin 3) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (γ : HB d J) :
    wch P J c R₀ N q h₂ ch i k t γ - wch P J c R₀ N q h₂ ch i k s γ =
      evs (fun a => chO q ch a i) k s t γ.1 + corr P J c R₀ N q h₂ k s t ch i γ := by
  unfold wch
  rw [corr_add q h₂ h.regular (C86.lists h) hm hD k hs hst ch i γ, ← evs_inc _ k hs hst]
  ring

theorem valid {k : ℕ} (hk : k < J) (γ : HB d J) : HR.D84G.ValidAt (𝐐) k γ := by
  intro i s t hs hst ht
  have w (ch : Fin 3) : |wch P J c R₀ N q h₂ ch i k t γ - wch P J c R₀ N q h₂ ch i k s γ| ≤
      2 * (𝐐).inc (𝐐).K i k s t γ + (𝐐).inc (𝐐).Dl i k s t γ := by
    rw [wch_inc q h₂ hD h hm hloc h9 hν hδ hC k ch i s t hs hst γ]
    refine (abs_add_le _ _).trans (add_le_add ?_ (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i ch s t hs hst ht γ))
    change _ ≤ 2 * (evs (onLink i) k 0 t γ.1 - evs (onLink i) k 0 s γ.1)
    rw [evs_inc _ k hs hst]
    exact evs_abs (fun x => chO_le q ch x i) k s t γ.1
  refine ⟨?_, Dl_nn q h₂ hD h hm hloc h9 hν hδ hC hk i s t hs hst ht γ, w 0, w 1⟩
  change 0 ≤ evs (onLink i) k 0 t γ.1 - evs (onLink i) k 0 s γ.1
  rw [evs_inc _ k hs hst]
  exact evs_nn (onLink_nn i) _ _ _ _

/-- `wf` of `Q84.Law`. That the law has mass one is part of group A of H.13 (modules W13_*, W13L_*)'s H7. -/
theorem wf (hs : AllMeasured b ε P hor d J c R₀ N) (hp : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    {k : ℕ} (hk : k < J) : HR.D84G.LocalWf (𝐐) k := by
  refine ⟨hp, fun i s h0 h1 => ?_, Eventually.of_forall fun γ => valid q h₂ hD h hm hloc h9 hν hδ hC hk γ⟩
  have w (ch : Fin 3) : Measurable (wch P J c R₀ N q h₂ ch i k s) :=
    ((evs_meas _ k 0 s).comp measurable_subtype_coe).add (corr_meas q h₂ hD hs k h0 ch i)
  exact ⟨(evs_meas _ k 0 s).comp measurable_subtype_coe, w 0, w 1,
    var_meas s (fun ch u hu _ => corr_meas q h₂ hD hs k hu ch i) h0 h1⟩

theorem C_left {k : ℕ} (hk : k < J) (e : Link d) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) (γ : HB d J) :
    ∃ l, Tendsto (fun s => (𝐐).C e k s γ) (𝓝[<] t) (𝓝 l) := by
  obtain ⟨l,hl⟩ := evs_left (fun a => chO q 1 a e) k t γ.1
  refine ⟨l + corr P J c R₀ N q h₂ k 0 t 1 e γ, hl.add ?_⟩
  have z : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => t - s) (𝓝 t) (𝓝 (t - t)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (Set.mem_Iio.mp hs)
  have v := (varpi_zero (Cs := Cs) (cs := 1/2) (ν := c.ν) (R₀ := R₀) (by norm_num) hν hδ hC).comp z
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ v)
  have m1 : ∀ᶠ s in 𝓝[<] t, max 0 (t - 1/2) < s :=
    (eventually_gt_nhds (max_lt h0 (by linarith))).filter_mono nhdsWithin_le_nhds
  filter_upwards [m1, self_mem_nhdsWithin] with s hs hst
  have s0 := ((le_max_left _ _).trans_lt hs).le
  have s1 := (le_max_right _ _).trans_lt hs
  have hst' : s < t := hst
  have g := (short' q h₂ hD h hm hloc h9 hk e γ).gap s0 hst' h1 (by linarith)
  have e' := Finset.single_le_sum (f := fun ch => |corr P J c R₀ N q h₂ k 0 t ch e γ - corr P J c R₀ N q h₂ k 0 s ch e γ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ 1)
  rw [Real.dist_eq, abs_sub_comm]
  exact e'.trans g

/-- `left` of `Q84.Law`: from (H11) with g = δ_x. -/
theorem left : J86S.LeftVersion (𝐐) := by
  have hc : ∀ k : Fin J, ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      Conserves Link.fst Link.snd (C86.core b ε P hor d J c R₀ N h₂ k γ) := fun k =>
    C86.H8b hD h₂ k.isLt h (C86.pair_moments hD h₂ k.isLt fun r ρ τ hp => hm r ρ τ (probes_mono hp (by norm_num))) C86.law_ac
  filter_upwards [ae_all_iff.mpr hc] with γ hγ
  intro (k : Fin J) x t h0 h1
  refine tendsto_nhds_limUnder ?_
  choose l hl using fun e => C_left q h₂ hD h hm hloc h9 hν hδ hC k.isLt e t h0 h1 γ
  let g : HI.Site d → ℝ := Pi.single x 1
  let K := C86.core b ε P hor d J c R₀ N h₂ k γ
  refine ⟨K.1 x 0 + ∑ e : Link d, (g e.snd - g e.fst) * (l e - K.2 e 0), ?_⟩
  have key : (fun s => K.1 x 0 + ∑ e : Link d, (g e.snd - g e.fst) * ((𝐐).C e k s γ - K.2 e 0)) =ᶠ[𝓝[<] t] fun s => K.1 x s := by
    have m : ∀ᶠ s in 𝓝[<] t, 0 < s := (eventually_gt_nhds h0).filter_mono nhdsWithin_le_nhds
    filter_upwards [m, self_mem_nhdsWithin] with s hs hst
    have hs1 : s ≤ 1 := (le_of_lt hst).trans h1
    have := hγ k g 0 s le_rfl hs.le hs1
    beta_reduce
    rw [show (∑ e : Link d, (g e.snd - g e.fst) * ((𝐐).C e k s γ - K.2 e 0)) = ∑ e : Link d, (g e.snd - g e.fst) * (K.2 e s - K.2 e 0) from
      Finset.sum_congr rfl fun e _ => by rw [C_core q h₂ hD k.isLt e s hs.le hs1 γ]]
    unfold C86P.defect at this
    simp only [g, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this ⊢
    change _ = K.1 x s
    linarith
  exact Tendsto.congr' key (tendsto_const_nhds.add (tendsto_finset_sum _ fun e _ => tendsto_const_nhds.mul ((hl e).sub tendsto_const_nhds)))
end reg

#print axioms time_law
#print axioms modulus
#print axioms wf
#print axioms left
end FH.C86Q
