/-
C86Q_TPath. `C86Q_Path` at the retained histories: the clauses of `Q84.LawA`
for the path `C86Q.path` which use no comparison with the exact trace.
`wfA` replaces `wf`: the path is measurable on the retained histories, which is
all that `Q84.LawA` needs (C86Q_TAssembly).
-/
import FH.C86Q_TWindows
import FH.C86Q_TAssembly
import FH.RQ_Cons

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.C86P.Physical (two two_mem)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

theorem pairK (hD : D.Good) (hm : AllMom b ε P hor d J c R₀ N) {k : ℕ} (hk : k < J) :
    RQ.PairK b ε P hor d J c R₀ N h₂ k hk (C86.noOrd d) (C86.noVer b ε hor d) :=
  fun _ _ hs hst ht => prefix_back (cov P hor d J) (hm _ _ _ (probes_mono (C86.pair_probes hD b ε hor h₂ k hk (two_mem hs hst ht)) (by norm_num)))

/-- `time` of `Q84.Law`. -/
theorem time_law (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    {k : ℕ} (hk : k < J) : Q84M.TimeInput (𝐐) k :=
  RQ.time_inputT (hk := hk) (ρ := C86.noOrd d) (τ := C86.noVer b ε hor d) hD h (pairK h₂ hD hm hk)
    (Q := 𝐐) (fun γ => γ) (Measure.QuasiMeasurePreserving.id _)
    ((RQ.law_ae b ε P hor d J c R₀ N).mono fun γ hγ x t _ _ => by rw [RQ.coreO_in hγ]; rfl)
    ((RQ.law_ae b ε P hor d J c R₀ N).mono fun γ hγ e t h0 h1 => by rw [RQ.coreO_in hγ]; exact C_core q h₂ hD hk e t h0 h1 γ)

/-! ### measurability -/

/-- the measurability of the potential on the retained histories, for normalized families -/
def AllMeasT (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T' E : Type} [Fintype T'] [Fintype E] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → ∀ a, Jet.Coord fun γ : Ts d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ.1 ∅

theorem on_measT {T' E : Type} [Fintype T'] [Fintype E] {r : Readout J T'} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : ∀ a, Jet.Coord fun γ : Ts d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ.1 ∅) (X : Finset (pmC d J P hor).Cell) :
    Jet.Coord fun γ : Ts d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).on X γ.1 ∅ := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  haveI := Fintype.ofFinite (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι
  unfold PotJ.on PotJ.read
  refine Jet.Coord.tsum fun a => ?_
  by_cases hd : Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) X
  · simpa only [if_pos hd] using Jet.Coord.const 0
  · simpa only [if_neg hd] using h a

theorem corr_measT (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (k : ℕ) {s t : ℝ} (hst : s ≤ t) (ch : Fin 3) (i : Link d) :
    Measurable fun γ : Ts d J => corr P J c R₀ N q h₂ k s t ch i γ.1 := by
  let x : ℕ → ℝ := fun m => if m = 0 then s else t
  have h := on_measT (hs _ _ _ (vary_probes q h₂ hD k 1 x (by intro m hm; interval_cases m; simpa [x] using hst) i)) Finset.univ
  have e (γ : HB d J) := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (wins_carry q h₂ (Wins.vary 1 x i) k (0,ch))
      (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
  have e' : (fun γ : Ts d J => corr P J c R₀ N q h₂ k s t ch i γ.1) = fun γ => (((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary 1 x i).O q h₂ k)
      ((Wins.vary 1 x i).V q h₂ k) N).on Finset.univ γ.1 ∅) (one ((0 : Fin 1),ch))).im := by
    funext γ
    have a := e γ.1
    rw [← on_fibre] at a
    rw [show (((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary 1 x i).O q h₂ k)
      ((Wins.vary 1 x i).V q h₂ k) N).on Finset.univ γ.1 ∅) (one ((0 : Fin 1),ch))) = _ from a]
    rw [Complex.I_mul_im, Complex.ofReal_re]
    rfl
  rw [e']
  exact Complex.measurable_im.comp (h _)

/-- measurable on Ts gives a measurable extension by 0 -/
theorem ind_meas (P : Params) {f : HB d J → ℝ} (h : Measurable fun γ : Ts d J => f γ.1) : Measurable ((Ts d J).indicator f) := by
  have m := RQ.Tq_meas P d J
  refine measurable_of_restrict_of_restrict_compl m ?_ ?_
  · refine (show (Ts d J).restrict ((Ts d J).indicator f) = fun γ : Ts d J => f γ.1 from ?_) ▸ h
    funext γ; exact Set.indicator_of_mem γ.2 f
  · refine (show (Ts d J)ᶜ.restrict ((Ts d J).indicator f) = fun _ => (0:ℝ) from ?_) ▸ measurable_const
    funext γ; exact Set.indicator_of_notMem γ.2 f

/-! ### the clauses which use H9 -/

section reg
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

include hD h hm hloc h9 in
theorem short' {k : ℕ} (hk : k < J) (i : Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    Short (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (HR.varpi Cs (1/2) c.ν δ₀ R₀) :=
  short q h₂ hD h hm hloc h9 hk i γ hγ

include hD h hm hloc h9 in
/-- `modulus` of `Q84.Law`, at every history. -/
theorem modulus {k : ℕ} (hk : k < J) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hh : t - s ≤ 1/2) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    (𝐐).inc (𝐐).Dl i k s t γ ≤ HR.varpi Cs (1/2) c.ν δ₀ R₀ (t - s) :=
  (short' q h₂ hD h hm hloc h9 hk i γ hγ).upper hs hst ht hh

include hD h hm hloc h9 hν hδ hC

theorem corr_gap {k : ℕ} (hk : k < J) (i : Link d) (ch : Fin 3) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    |corr P J c R₀ N q h₂ k s t ch i γ| ≤ (𝐐).inc (𝐐).Dl i k s t γ := by
  have a := (short' q h₂ hD h hm hloc h9 hk i γ hγ).lower (varpi_zero (by norm_num) hν hδ hC) hs hst ht
  have e := corr_add q h₂ h hm hD k hs hst ch i γ hγ
  have e' := Finset.single_le_sum (f := fun ch => |corr P J c R₀ N q h₂ k 0 t ch i γ - corr P J c R₀ N q h₂ k 0 s ch i γ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ch)
  rw [show corr P J c R₀ N q h₂ k s t ch i γ = corr P J c R₀ N q h₂ k 0 t ch i γ - corr P J c R₀ N q h₂ k 0 s ch i γ by rw [e]; ring]
  exact e'.trans a

theorem Dl_nn {k : ℕ} (hk : k < J) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    0 ≤ (𝐐).inc (𝐐).Dl i k s t γ :=
  (abs_nonneg _).trans (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 0 s t hs hst ht γ hγ)

theorem wch_inc (k : ℕ) (ch : Fin 3) (i : Link d) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    wch P J c R₀ N q h₂ ch i k t γ - wch P J c R₀ N q h₂ ch i k s γ =
      evs (fun a => chO q ch a i) k s t γ.1 + corr P J c R₀ N q h₂ k s t ch i γ := by
  unfold wch
  rw [corr_add q h₂ h hm hD k hs hst ch i γ hγ, ← evs_inc _ k hs hst]
  ring

theorem valid {k : ℕ} (hk : k < J) (γ : HB d J) (hγ : γ ∈ Ts d J) : HR.D84G.ValidAt (𝐐) k γ := by
  intro i s t hs hst ht
  have w (ch : Fin 3) : |wch P J c R₀ N q h₂ ch i k t γ - wch P J c R₀ N q h₂ ch i k s γ| ≤
      2 * (𝐐).inc (𝐐).K i k s t γ + (𝐐).inc (𝐐).Dl i k s t γ := by
    rw [wch_inc q h₂ hD h hm hloc h9 hν hδ hC k ch i s t hs hst γ hγ]
    refine (abs_add_le _ _).trans (add_le_add ?_ (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i ch s t hs hst ht γ hγ))
    change _ ≤ 2 * (evs (onLink i) k 0 t γ.1 - evs (onLink i) k 0 s γ.1)
    rw [evs_inc _ k hs hst]
    exact evs_abs (fun x => chO_le q ch x i) k s t γ.1
  refine ⟨?_, Dl_nn q h₂ hD h hm hloc h9 hν hδ hC hk i s t hs hst ht γ hγ, w 0, w 1⟩
  change 0 ≤ evs (onLink i) k 0 t γ.1 - evs (onLink i) k 0 s γ.1
  rw [evs_inc _ k hs hst]
  exact evs_nn (onLink_nn i) _ _ _ _

theorem C_left {k : ℕ} (hk : k < J) (e : Link d) (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) (γ : HB d J) (hγ : γ ∈ Ts d J) :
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
  have g := (short' q h₂ hD h hm hloc h9 hk e γ hγ).gap s0 hst' h1 (by linarith)
  have e' := Finset.single_le_sum (f := fun ch => |corr P J c R₀ N q h₂ k 0 t ch e γ - corr P J c R₀ N q h₂ k 0 s ch e γ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ 1)
  rw [Real.dist_eq, abs_sub_comm]
  exact e'.trans g

/-- `left` of `Q84.Law`: from (H11) with g = δ_x. -/
theorem left : J86S.LeftVersion (𝐐) := by
  have hc : ∀ k : Fin J, ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      Conserves Link.fst Link.snd (RQ.coreO b ε P hor d J c R₀ N h₂ k γ) := fun k =>
    RQ.H8bT (hk := k.isLt) (ρ := C86.noOrd d) (τ := C86.noVer b ε hor d) hD h (pairK h₂ hD hm k.isLt) C86.law_ac
  filter_upwards [ae_all_iff.mpr hc, RQ.law_ae b ε P hor d J c R₀ N] with γ hcγ hγ
  intro (k : Fin J) x t h0 h1
  refine tendsto_nhds_limUnder ?_
  choose l hl using fun e => C_left q h₂ hD h hm hloc h9 hν hδ hC k.isLt e t h0 h1 γ hγ
  let g : HI.Site d → ℝ := Pi.single x 1
  let K := C86.core b ε P hor d J c R₀ N h₂ k γ
  refine ⟨K.1 x 0 + ∑ e : Link d, (g e.snd - g e.fst) * (l e - K.2 e 0), ?_⟩
  have key : (fun s => K.1 x 0 + ∑ e : Link d, (g e.snd - g e.fst) * ((𝐐).C e k s γ - K.2 e 0)) =ᶠ[𝓝[<] t] fun s => K.1 x s := by
    have m : ∀ᶠ s in 𝓝[<] t, 0 < s := (eventually_gt_nhds h0).filter_mono nhdsWithin_le_nhds
    filter_upwards [m, self_mem_nhdsWithin] with s hs hst
    have hs1 : s ≤ 1 := (le_of_lt hst).trans h1
    have := hcγ k g 0 s le_rfl hs.le hs1
    rw [RQ.coreO_in hγ] at this
    beta_reduce
    rw [show (∑ e : Link d, (g e.snd - g e.fst) * ((𝐐).C e k s γ - K.2 e 0)) = ∑ e : Link d, (g e.snd - g e.fst) * (K.2 e s - K.2 e 0) from
      Finset.sum_congr rfl fun e _ => by rw [C_core q h₂ hD k.isLt e s hs.le hs1 γ]]
    unfold C86P.defect at this
    simp only [g, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this ⊢
    change _ = K.1 x s
    linarith
  exact Tendsto.congr' key (tendsto_const_nhds.add (tendsto_finset_sum _ fun e _ => tendsto_const_nhds.mul ((hl e).sub tendsto_const_nhds)))
end reg


section wfA
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC

/-- `wf` of `Q84.LawA` -/
theorem wfA (hs : AllMeasT b ε P hor d J c R₀ N) (hp : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    {k : ℕ} (hk : k < J) : HR.D84G.LocalA (𝐐) k := by
  have hT := RQ.law_ae b ε P hor d J c R₀ N
  have vv := valid q h₂ hD h hm hloc h9 hν hδ hC hk
  refine ⟨hp, Ts d J, hT, hp, ?_, ?_, ?_⟩
  · intro i j ω s t h₀ h₁ h₂'
    by_cases hω : ω ∈ Ts d J
    · have hv := vv ω hω i s t h₀ h₁ h₂'
      simp only [HR.Path.inc, HR.D84G.localPath, HR.D84G.keep, Set.indicator_of_mem hω]
      exact ⟨hv.1, hv.2.1⟩
    · simp [HR.Path.inc, HR.D84G.localPath, HR.D84G.keep, Set.indicator_of_notMem hω]
  · intro i j s h0 h1
    have ev (a : Ac d → ℝ) : Measurable fun γ : Ts d J => evs a k 0 s γ.1.1 :=
      ((evs_meas a k 0 s).comp measurable_subtype_coe).comp measurable_subtype_coe
    have w (ch : Fin 3) : Measurable fun γ : Ts d J => wch P J c R₀ N q h₂ ch i k s γ.1 := (ev _).add (corr_measT q h₂ hD hs k h0 ch i)
    exact ⟨ind_meas P (ev _), ind_meas P (w 0), ind_meas P (w 1),
      ind_meas P (var_meas (F := fun (γ : Ts d J) ch u => corr P J c R₀ N q h₂ k 0 u ch i γ.1) s (fun ch u hu _ => corr_measT q h₂ hD hs k hu ch i) h0 h1)⟩
  · intro i j ω s t h₀ h₁ h₂'
    by_cases hω : ω ∈ Ts d J
    · have hv := vv ω hω i s t h₀ h₁ h₂'
      simp only [HR.Path.inc, HR.D84G.localPath, HR.D84G.keep, Set.indicator_of_mem hω]
      exact hv.2.2
    · simp [HR.Path.inc, HR.D84G.localPath, HR.D84G.keep, Set.indicator_of_notMem hω]
end wfA

#print axioms time_law
#print axioms modulus
#print axioms wfA
#print axioms left
end FH.C86Q.TT
