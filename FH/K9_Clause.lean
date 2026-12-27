/-
K9_Clause. **`Clause3`** (H.19) from the pathwise identity `split`, the bare limit
`V84KB.bz_int`, the bounds of K9_Size and the inputs hX, hZ, hR of FH/K8_C3.lean.
Remaining hypotheses besides the regional ones, for the lift:
  hI, h3   the discrete term as the mean of `T3` (`C3Int` of K9_List)
  hz       H.8(a) for the cut families (`K8.zero_cut`)
-/
import FH.K9_Ev
import FH.V84K_Bare
import FH.V84K_Corr
import FH.K8_C3

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz events DenLoc ZeroT)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)
open FH.W13.Phys (nE)
open RQ (EarlierT)
open FH.C86Q.TT
open FH.C86Q.Wire (H9T)
open FH.V84KB (bz bz_eq bz_int rr evz square_evz Vc_meas rr_const cn cn_meas)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E} {m : ℕ}

theorem Ab_bz (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (hm : 0 < m) (hd : J ∣ m) (z : Link d × Fin J) (γ : HB d J) :
    Ab b ε P hor J c R₀ N ρ f o l m z γ = bz b ε P hor c R₀ N (onLink z.1) f o m 1 2 z γ := by
  rw [Ab_ev lo hm hd, bz_eq _ _ _ hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (γ.1.2 i ∈ FH.V84KB.cel z.2) ↔ ((z.2:ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ z.2 + 1) := Iff.rfl
  simp only [e]
  split_ifs
  · congr 2; funext s s'
    unfold rr
    rw [Vt_in _ (pt_mem (Jpos J) _ _ _ _), Vt_in _ (pt_mem (Jpos J) _ _ _ _)]
  · rfl

/-- real integrals of a finite sum of labels, as the mean of the scope -/
theorem mean_fin {α Ω : Type*} [Fintype α] [Countable α] [MeasurableSpace Ω] (μ : Measure Ω) (G : α → Ω → ℂ) :
    (J86S.Scope.series (inferInstance : Countable α)).mean μ G = (∫ ω, ∑ a, G a ω ∂μ).re := by
  unfold J86S.Scope.mean
  congr 1
  exact integral_congr_ae (ae_of_all _ fun γ => tsum_fintype _)

theorem int6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f0 f1 f2 f3 f4 f5 : Ω → ℂ} (i0 : Integrable f0 μ) (i1 : Integrable f1 μ)
    (i2 : Integrable f2 μ) (i3 : Integrable f3 μ) (i4 : Integrable f4 μ) (i5 : Integrable f5 μ) :
    ∫ ω, (f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂μ =
      ∫ ω, f0 ω ∂μ + ∫ ω, f1 ω ∂μ + ∫ ω, f2 ω ∂μ + ∫ ω, f3 ω ∂μ + ∫ ω, f4 ω ∂μ + ∫ ω, f5 ω ∂μ := by
  have a1 := integral_add i0 i1
  have a2 := integral_add (i0.add i1) i2
  have a3 := integral_add ((i0.add i1).add i2) i3
  have a4 := integral_add (((i0.add i1).add i2).add i3) i4
  have a5 := integral_add ((((i0.add i1).add i2).add i3).add i4) i5
  simp only [Pi.add_apply] at a1 a2 a3 a4 a5
  rw [a5, a4, a3, a2, a1]

variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
  {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
  {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8)
  (hT : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84KF.TameT b ε P hor d J c R₀ N (Readout.sample u hu)
    (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
  (hE : Integrable (fun γ : HB d J => (1 + nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N))
  (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
  (f o)

include hD h₂ hp hF h8 in
/-- one bound of all rows, moved or not -/
theorem W_bd : ∃ H : ℝ, 0 ≤ H ∧ ∀ γ ∈ Tz d J, (∀ m r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ‖ ≤ H) ∧
    ∀ m r s (k : Fin (m^2)) e, ‖Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ H := by
  obtain ⟨H, H0, hH⟩ := rr_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp f o
  refine ⟨H, H0, fun γ hγ => ⟨fun m r s k e => ?_, fun m r s k e => ?_⟩⟩
  · unfold Ww; rw [Vt_in _ (pt_mem (Jpos J) _ _ _ _)]; exact hH _ _ e γ hγ
  · unfold Wc; rw [Vt_in _ (FH.V84KB.ct_mem _ _)]; exact hH _ _ e γ hγ

section meas
variable {μ : Measure (HB d J)}
  (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) μ)
theorem avB_meas {g : Bool → Bool → HB d J → ℂ} (h : ∀ s s', AEStronglyMeasurable (g s s') μ) : AEStronglyMeasurable (fun γ => avB fun s s' => g s s' γ) μ := by
  unfold avB
  simp only [div_eq_mul_inv]
  exact (Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => h s s').mul_const _
theorem avk {p : Bool → Bool → Fin (m^2) → Prop} [∀ s s', DecidablePred (p s s')] {g : Bool → Bool → Fin (m^2) → HB d J → ℂ}
    (h : ∀ s s' k, AEStronglyMeasurable (g s s' k) μ) : AEStronglyMeasurable (fun γ => avB fun s s' => ∑ k, if p s s' k then g s s' k γ else 0) μ :=
  avB_meas fun s s' => Finset.aestronglyMeasurable_fun_sum _ fun k _ => by
    by_cases hk : p s s' k
    · simp only [if_pos hk]; exact h _ _ _
    · simp only [if_neg hk]; exact aestronglyMeasurable_const
include hs
theorem co_meas (s s' k) (a : Lab' b ε P hor d J c R₀ N) (v) : AEStronglyMeasurable (fun γ => co b ε P hor J c R₀ N ρ τ m s s' k a γ v) μ := hs m _ _ _ _
theorem Gb_meas (s s' k e) : AEStronglyMeasurable (Gb b ε P hor J c R₀ N ρ τ f l m s s' k e) μ := by
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  have : Gb b ε P hor J c R₀ N ρ τ f l m s s' k e = fun γ => ∑ z, p3 (d := d) (f e) (l e) k 1 z * ∑ z', p3 (d := d) (f e) (l e) k 3 z' *
      ∑ a : Lab' b ε P hor d J c R₀ N, co b ε P hor J c R₀ N ρ τ m s s' k a γ (update (update vacant 1 (some z)) 3 (some z')) := by
    funext γ
    unfold Gb
    rw [Sw.blk_two _ (by decide)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [on_lab]; rfl
  rw [this]
  exact Finset.aestronglyMeasurable_fun_sum _ fun z _ => (Finset.aestronglyMeasurable_fun_sum _ fun z' _ =>
    (Finset.aestronglyMeasurable_fun_sum _ fun a _ => co_meas hs s s' k a _).const_mul _).const_mul _
omit hs in
theorem Sb_meas (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (k : Fin (m^2)) (e : Link d) :
    AEStronglyMeasurable (Sb (d := d) J ρ f l m k e) μ := by
  have : Sb (d := d) J ρ f l m k e = fun γ => ((cn (onLink e) (bin J (m^2) k) γ : ℝ) : ℂ) := by
    funext γ; rw [Sb_eq lo]; rfl
  rw [this]
  exact (Complex.measurable_ofReal.comp (cn_meas _ (bin_meas _ _ k))).aestronglyMeasurable
end meas

include hD h hm hloc h9 hν hδ hC hp hT hE hF h8
set_option maxHeartbeats 1000000 in
/-- **`Clause3`** -/
theorem clause3 [Countable (Lab' b ε P hor d J c R₀ N)] [IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)]
    (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (lv : ∀ s v e, τ s v (l e) = 0)
    (hev : EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    (hz : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (hI : ∀ m s s' k e, Integrable (T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e) (Interface.law b ε P hor d J c R₀ N))
    (h3 : ∀ m, disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m = avB fun s s' => ∑ e, ∑ k, ∫ γ, T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ ∂Interface.law b ε P hor d J c R₀ N)
    (cs : J86D.Join.Costs) (hc1 : 1 ≤ cs.density) (hc2 : 1 ≤ cs.current) (hc : 1 ≤ cs.linked) :
    V84K.Clause3 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) (J86.E.nearby J) f o cs l ρ τ := by
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  intro g hg
  set μ := Interface.law b ε P hor d J c R₀ N with hμ
  obtain ⟨H, H0, hH⟩ := W_bd (h₂ := h₂) (hD := hD) (hp := hp) (F := F) (hF := hF) (h8 := h8) (f := f) (o := o)
  have Vm (e : Link d) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) := Vc_meas hD h₂ (hT 1) (f e) u hu
  have cm (m r s) (k : Fin (m^2)) (e : Link d) : AEStronglyMeasurable (Wc b ε P hor J c R₀ N f o m r s k e) μ := by
    refine AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const
    refine (Vm e _ (FH.V84KB.ct_mem (kc J k) (rawk J m (if r then 2 else 1) s k))).congr (ae_of_all _ fun γ => ?_)
    exact (Vt_in _ (FH.V84KB.ct_mem _ _) γ).symm
  have wm (m r s) (k : Fin (m^2)) (e : Link d) : AEStronglyMeasurable (Ww b ε P hor J c R₀ N f o m r s k e) μ := by
    refine AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const
    refine (Vm e _ (pt_mem (Jpos J) m (if r then 2 else 1) s k)).congr (ae_of_all _ fun γ => ?_)
    exact (Vt_in _ (pt_mem (Jpos J) _ _ _ _) γ).symm
  have Km (m a z) : AEStronglyMeasurable (fun γ => Kl b ε P hor J c R₀ N ρ τ f o l m a γ z) μ :=
    avk fun s s' k => (co_meas hs s s' k a _).mul ((cm m false s k z.1).mul (cm m true s' k z.1))
  have Kvm (m a z x) : AEStronglyMeasurable (fun γ => Klv b ε P hor J c R₀ N ρ τ f o l m a γ z x) μ :=
    ((avk fun s s' k => (co_meas hs s s' k a _).mul (cm m true s' k z.1)).add
      (avk fun s s' k => (co_meas hs s s' k a _).mul (cm m false s k z.1))).const_mul _
  have Kvvm (m a z x y) : AEStronglyMeasurable (fun γ => Kvv b ε P hor J c R₀ N ρ τ l m a γ z x y) μ :=
    avk fun s s' k => co_meas hs s s' k a _
  have Xm (m k i) : AEStronglyMeasurable (Xb b ε P hor J c R₀ N ρ τ f l m k i) μ :=
    avk fun s s' j => (Sb_meas (f := f) (lo := lo) (k := j) (e := i)).mul (Gb_meas (f := f) (hs := hs) (s := s) (s' := s') (k := j) (e := i))
  have Zm (m a k i) : AEStronglyMeasurable (Zb b ε P hor J c R₀ N ρ τ f l m a k i) μ :=
    avk fun s s' j => (co_meas hs s s' j a _).mul (Gb_meas (f := f) (hs := hs) (s := s) (s' := s') (k := j) (e := i))
  have Erm (m) : AEStronglyMeasurable (fun γ => ∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ) μ := by
    refine (Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_).add (Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_)
    · exact avB_meas fun s s' => Finset.aestronglyMeasurable_fun_sum _ fun e _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (co_meas hs s s' k a _).mul (((wm m _ s k e).mul (wm m _ s' k e)).sub ((cm m _ s k e).mul (cm m _ s' k e)))
    · exact avB_meas fun s s' => Finset.aestronglyMeasurable_fun_sum _ fun e _ => Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun x _ => (((co_meas hs s s' k a _).mul ((wm m _ s' k e).sub (cm m _ s' k e))).add
          ((co_meas hs s s' k a _).mul ((wm m _ s k e).sub (cm m _ s k e)))).const_mul _
  have hX := FH.K8.hX (f := f) q h₂ hF h8 hp hden hz lo hc1
  have hZ := FH.K8.hZ (f := f) hF h8 hp hden hz lo lv hev hc1 hc2
  have hR := FH.K8.hR (f := f) (o := o) (l := l) q h₂ hD h hm hloc h9 hν hδ hC inferInstance hF h8 hp fun m _ _ => Erm m
  -- the bare part
  have Bz (z : Link d × Fin J) := bz_int q h₂ hD h hm hloc h9 hν hδ hC hp hT hE hF h8 (w := onLink z.1) (W := 1) (fun x => by
    rcases onLink_01 z.1 x with h | h <;> simp [h]) f o one_pos two_pos z
  have L1 : Tendsto (fun m : ℕ => ∑ z : Link d × Fin J, ∫ γ, bz b ε P hor c R₀ N (onLink z.1) f o m 1 2 z γ ∂μ) (FJ J)
      (𝓝 ((J86S.Events.A (events P J c R₀ N q h₂) f o : ℝ) : ℂ)) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Link d × Fin J)) fun z _ => (Bz z).2.2
    have e : ((J86S.Events.A (events P J c R₀ N q h₂) f o : ℝ) : ℂ) =
        ∑ z : Link d × Fin J, ((∫ γ, evz P J c R₀ N q h₂ (onLink z.1) f o z γ ∂μ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl fun (z : Link d × Fin J) _ => integral_congr_ae (ae_of_all _ fun γ => square_evz q h₂ f o z γ)
    rw [e]; exact this.mono_left inf_le_left
  have g2 : 0 < g / 2 := half_pos hg
  have E1 := (Metric.tendsto_nhds.1 L1) _ g2
  have E2 := (Metric.tendsto_nhds.1 hR) _ g2
  refine Frequently.filter_mono (Eventually.frequently (f := FJ J) ?_) inf_le_left
  filter_upwards [E1, E2, FJ_dvd, hX, hZ] with m h1 h2 hm' x1 z1
  obtain ⟨m0, hd⟩ := hm'
  refine ⟨⟨Xb b ε P hor J c R₀ N ρ τ f l m, Zb b ε P hor J c R₀ N ρ τ f l m⟩,
    ⟨fun a ω z => Kl b ε P hor J c R₀ N ρ τ f o l m a ω z, fun a ω z x => Klv b ε P hor J c R₀ N ρ τ f o l m a ω z x,
      fun a ω z x y => Kvv b ε P hor J c R₀ N ρ τ l m a ω z x y⟩,
    ⟨fun k i => Xm m k i, x1, fun a _ k i => Zm m a k i, fun a _ k i => z1 a k i⟩, ?_, ?_⟩
  · have row {γ : HB d J} (gd : Goods b ε P hor d J c R₀ N h₂ γ) {r} (hr : J86S.Bounds (path b ε P hor d J c R₀ N q h₂) f o γ r)
        (z : Link d × Fin J) (r') (s) (k : Fin (m^2)) (hk : kc J k = z.2) : ‖Wc b ε P hor J c R₀ N f o m r' s k z.1 γ‖ ≤ r z := by
      unfold Wc
      rw [hk]
      have cm := ctime_mem z.2 (rawk J m (if r' then 2 else 1) s k)
      have := row_bound q h₂ hD h hm hloc h9 hν hδ hC gd f o hr z.1 z.2 (s := ctime z.2 (rawk J m (if r' then 2 else 1) s k) - (z.2:ℕ)) ⟨by linarith [cm.1], by linarith [cm.2]⟩
      rwa [add_sub_cancel] at this
    have mass (a : Lab' b ε P hor d J c R₀ N) : F a.1 ≤ cs.linked * (book F hF).mass a := le_mul_of_one_le_left (hF a.1) hc
    refine ⟨fun a z _ => ⟨Km m a z, ?_⟩, fun a z _ x _ => ⟨Kvm m a z x, ?_⟩, fun a z _ x _ y _ => ⟨Kvvm m a z x y, ?_⟩⟩
    · filter_upwards [goods_ae h₂ hD h hm, RQ.law_ae b ε P hor d J c R₀ N] with γ gd hγ r hr
      rw [Fin.prod_univ_two]
      exact (Kl_le hF h8 hp hγ a z (hr.nn z) (row gd hr z)).trans (mul_le_mul_of_nonneg_right (mass a) (mul_nonneg (hr.nn z) (hr.nn z)))
    · filter_upwards [goods_ae h₂ hD h hm, RQ.law_ae b ε P hor d J c R₀ N] with γ gd hγ r hr
      rw [Fin.prod_univ_one]
      exact (Klv_le hF h8 hp hγ a z x (hr.nn z) (row gd hr z)).trans (mul_le_mul_of_nonneg_right (mass a) (hr.nn z))
    · filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
      exact (Kvv_le hF h8 hp hγ a z x y).trans (mass a)
  -- integrability of the pieces
  have i0 : Integrable (fun γ => ∑ z, Ab b ε P hor J c R₀ N ρ f o l m z γ) μ :=
    integrable_finset_sum _ fun z _ => ((Bz z).1 m).congr (ae_of_all _ fun γ => (Ab_bz lo m0 hd z γ).symm)
  have i1 : Integrable (fun γ => ∑ a, J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ)) μ :=
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun z _ => Integrable.of_bound (Km m a z) (F a.1 * (H*H)) (by
      filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
      exact Kl_le hF h8 hp hγ a z H0 fun r s k _ => (hH γ hγ).2 _ _ _ _ _)
  have i2 : Integrable (fun γ => ∑ a, J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ)) μ :=
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun z _ => integrable_finset_sum _ fun x _ =>
      ((Integrable.of_bound (Kvm m a z x) (F a.1 * H) (by
        filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
        exact Klv_le hF h8 hp hγ a z x H0 fun r s k _ => (hH γ hγ).2 _ _ _ _ _)).const_mul _).const_mul _
  have i4 : Integrable (fun γ => ∑ a, J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ)) μ :=
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun z _ => integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ =>
      ((Integrable.of_bound (Kvvm m a z x y) (F a.1) (by
        filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
        exact Kvv_le hF h8 hp hγ a z x y)).const_mul _).const_mul _
  have i5 : Integrable (fun γ => ∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ) μ := by
    refine Integrable.of_bound (Erm m) (∑ a : Lab' b ε P hor d J c R₀ N, Fintype.card (Link d) * (F a.1 * (2 * H * (H+H))) +
      ∑ a : Lab' b ε P hor d J c R₀ N, (∑ e, ∑ x, |f e x|) * (F a.1 * (2 * (H+H)))) ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    have b3 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ - Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ H+H :=
      fun r s k e => (norm_sub_le _ _).trans (add_le_add ((hH γ hγ).1 _ _ _ _ _) ((hH γ hγ).2 _ _ _ _ _))
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)))
    · exact Er1_le hF h8 hp hγ a H0 (add_nonneg H0 H0) (fun r s k e => (hH γ hγ).1 _ _ _ _ _) (fun r s k e => (hH γ hγ).2 _ _ _ _ _) b3
    · exact Er2_le hF h8 hp hγ a (add_nonneg H0 H0) b3
  have iT (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ k, T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ) μ :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun k _ => hI m s s' k e
  have iA : Integrable (fun γ => avB fun s s' => ∑ e, ∑ k, T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ) μ := by
    unfold avB
    exact (integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => iT s s').div_const _
  have T : disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m = ∫ γ, (avB fun s s' => ∑ e, ∑ k, T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ) ∂μ := by
    rw [h3, ← FH.K8.avB_int iT]
    congr 1; funext s s'
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun k _ => hI m s s' k e]
    exact Finset.sum_congr rfl fun e _ => (integral_finset_sum _ fun k _ => hI m s s' k e).symm
  let Yv : HB d J → ℂ := fun γ => ∑ q, ∑ e, (Xb b ε P hor J c R₀ N ρ τ f l m q e γ + ∑ a, Zb b ε P hor J c R₀ N ρ τ f l m a q e γ)
  have sp := (RQ.law_ae b ε P hor d J c R₀ N).mono fun γ hγ => split (f := f) (o := o) hF lo lv hev hden m0 hd hD h₂ hγ
  have i3 : Integrable Yv μ := by
    refine ((((iA.sub i0).sub i1).sub i2).sub i4 |>.sub i5).congr ?_
    filter_upwards [sp] with γ e
    simp only [Pi.sub_apply]
    rw [e]; ring
  have key : disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m = ∑ z : Link d × Fin J, ∫ γ, bz b ε P hor c R₀ N (onLink z.1) f o m 1 2 z γ ∂μ +
      ∫ γ, ∑ a, J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ) ∂μ +
      ∫ γ, ∑ a, J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ) ∂μ + ∫ γ, Yv γ ∂μ +
      ∫ γ, ∑ a, J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ) ∂μ +
      ∫ γ, (∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ) ∂μ := by
    have e0 : ∑ z : Link d × Fin J, ∫ γ, bz b ε P hor c R₀ N (onLink z.1) f o m 1 2 z γ ∂μ = ∫ γ, ∑ z, Ab b ε P hor J c R₀ N ρ f o l m z γ ∂μ := by
      rw [← integral_finset_sum _ fun z _ => (Bz z).1 m]
      exact integral_congr_ae (ae_of_all _ fun γ => Finset.sum_congr rfl fun z _ => (Ab_bz lo m0 hd z γ).symm)
    rw [T, e0]
    exact (integral_congr_ae sp).trans (int6 i0 i1 i2 i3 i4 i5)
  have Ym : J86S.Third.mean (Q := path b ε P hor d J c R₀ N q h₂) ⟨Xb b ε P hor J c R₀ N ρ τ f l m, Zb b ε P hor J c R₀ N ρ τ f l m⟩ (.series inferInstance) =
      (∫ γ, Yv γ ∂μ).re := by
    unfold J86S.Third.mean
    have e (γ : HB d J) : J86S.Third.value (Q := path b ε P hor d J c R₀ N q h₂) ⟨Xb b ε P hor J c R₀ N ρ τ f l m, Zb b ε P hor J c R₀ N ρ τ f l m⟩
        (.series inferInstance) γ = Yv γ := by
      change ∑ k, ∑ i, (Xb b ε P hor J c R₀ N ρ τ f l m k i γ + ∑' a, Zb b ε P hor J c R₀ N ρ τ f l m a k i γ) = _
      simp only [tsum_fintype]
      rfl
    refine (integral_congr_ae (ae_of_all _ fun γ => congrArg Complex.re (e γ))).trans ?_
    exact integral_re i3
  have M1 := mean_fin μ fun a γ => J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ)
  have M2 := mean_fin μ fun a γ => J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ)
  have M4 := mean_fin μ fun a γ => J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ)
  have fin : J86S.Events.A (events P J c R₀ N q h₂) f o + (∫ γ, ∑ a, J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ) ∂μ).re +
      (∫ γ, ∑ a, J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ) ∂μ).re + (∫ γ, Yv γ ∂μ).re +
      (∫ γ, ∑ a, J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ) ∂μ).re ≤ (disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re + g := by
    rw [key]
    rw [dist_eq_norm] at h1
    rw [dist_zero_right] at h2
    have k1 := (Complex.abs_re_le_norm _).trans h1.le
    have k2 := (Complex.abs_re_le_norm _).trans h2.le
    rw [Complex.sub_re, Complex.ofReal_re] at k1
    simp only [Complex.add_re]
    linarith [(abs_le.1 k1).1, (abs_le.1 k2).1]
  rw [← M1, ← M2, ← M4, ← Ym] at fin
  exact fin
end FH.K9
#print axioms FH.K9.clause3
