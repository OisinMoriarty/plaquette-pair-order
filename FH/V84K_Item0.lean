/-
V84K_Item0. **Term 1 of H.13 (AA R R' with the bare squares) and the squares, PROVED** for the actual model.
* `item0_of`, `itemB_of`: `Item0` and `ItemB` from locality, the localized norm, (H12) and integrability;
* `item0`, `itemB`      : for `coupA` and the family ro3, ve3 under `EarlierT` and `H9T`;
* `s0`, `sb`            : the final forms `NeedAt S0`, `NeedAt SB` at the call sites.
-/
import FH.V84K_Corr
import FH.V84K_LiftH
import FH.K8_Supply

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KB
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86Q FH.C86Q.TT FH.V84S FH.K9
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.V84K (LDom Tz events DenLoc Item0 ItemB)
open FH.Q84.Need (cutO cutV)
open FH.W13.Phys (nE)
open FH.K8 (dc dc_mem mul_avB avB_int)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
  {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
  {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8)
  (hT : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84KF.TameT b ε P hor d J c R₀ N (Readout.sample u hu)
    (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
  (hE : Integrable (fun γ : HB d J => (1 + nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N))
  (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
  (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
include hD h hm hloc h9 hν hδ hC hp hT hE hF h8

/-- **`ItemB`** -/
theorem itemB_of : ItemB (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ f o := by
  have B (z : Link d × Fin J) {w : Ac d → ℝ} {W : ℝ} (hw : ∀ a, |w a| ≤ W) :=
    (bz_int q h₂ hD h hm hloc h9 hν hδ hC hp hT hE hF h8 hw f o one_pos one_pos z).2.1
  constructor
  · intro (z : Link d × Fin J)
    refine (B z (w := onLink z.1) (W := 1) fun a => ?_).congr (ae_of_all _ fun γ => (square_evz q h₂ f o z γ).symm)
    rw [abs_of_nonneg (onLink_nn _ _)]
    exact (Finset.single_le_sum (f := fun i => onLink i a) (fun i _ => onLink_nn i a) (Finset.mem_univ z.1)).trans (onLink_sum a)
  · intro (z : Link d × Fin J)
    refine (B z (w := fun a => q.u a z.1 ^ 2) (W := 4) fun a => ?_).1.congr (ae_of_all _ fun γ => (bare_evz q h₂ f o z γ).symm)
    have o1 : onLink z.1 a ≤ 1 := (Finset.single_le_sum (f := fun i => onLink i a) (fun i _ => onLink_nn i a) (Finset.mem_univ z.1)).trans (onLink_sum a)
    have u2 := (q.u_le a z.1).trans (by linarith : _ ≤ (2:ℝ))
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (q.u a z.1)]

/-- the error tends to zero almost surely, m divisible by J -/
theorem er_lim [Fintype (Lab' b ε P hor d J c R₀ N)] :
    ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, Tendsto (fun m : ℕ => er b ε P hor c R₀ N ρ τ a f o m γ) (atTop ⊓ 𝓟 {m | J ∣ m}) (𝓝 0) := by
  obtain ⟨H, H0, hH⟩ := rr_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp f o
  have card : (Fintype.card Bool : ℝ) ≤ 8 := by simp; norm_num
  filter_upwards [goods_ae h₂ hD h hm, RQ.law_ae b ε P hor d J c R₀ N, FH.C86.law_ac.ae_le (FH.C86B.closed_muB (J := J) P (∅ : Finset (MkB d J)))] with γ g hγ hcl
  set S : ℝ := (Fintype.card (Link d))^2 * (∑ α : Lab' b ε P hor d J c R₀ N, F α.1) with hS
  have S0 : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ => hF α.1)
  rw [Metric.tendsto_nhds]
  intro x hx
  let δ := x / (2 * (S * (2 * H) + 1))
  have dp : 0 < 2 * (S * (2 * H) + 1) := by positivity
  have δ0 : 0 < δ := div_pos hx dp
  have os : ∀ᶠ m : ℕ in atTop, ∀ e : Link d, J ∣ m → ∀ (cc : ℝ), 1 ≤ cc → ∀ r (k : ℕ), k < m^2 →
      ‖Vt b ε P hor J c R₀ N (f e) (V84S.pt J m cc r k) γ - Vt b ε P hor J c R₀ N (f e) (ctime (ucell J m k) (rawk J m cc r k)) γ‖ ≤ δ :=
    eventually_all.2 fun e => osc q h₂ hD h hm hloc h9 hν hδ hC g hcl.closes (f e) δ0
  rw [eventually_inf_principal]
  filter_upwards [os, eventually_gt_atTop 0] with m hm1 m0 hd
  have near (s : Bool) (e : Link d) (k : Fin (m^2)) : ‖rr b ε P hor c R₀ N f o m 1 e s k γ - rc b ε P hor c R₀ N f o m e s k γ‖ ≤ δ := by
    have t := hm1 e hd 1 le_rfl s k k.isLt
    rw [Vt_in _ (pt_mem (Jpos J) _ _ _ _), ← dc_ucell m0 hd k] at t
    unfold rr rc
    rw [sub_sub_sub_cancel_right]; exact t
  have r1 (s : Bool) (e : Link d) (k : Fin (m^2)) : ‖rr b ε P hor c R₀ N f o m 1 e s k γ‖ ≤ H := hH _ _ e γ hγ
  have r2 (s : Bool) (e : Link d) (k : Fin (m^2)) : ‖rc b ε P hor c R₀ N f o m e s k γ‖ ≤ H := by
    unfold rc; rw [Vt_in _ (ct_mem _ _)]; exact hH _ _ e γ hγ
  have bd := er_bd (a := a) hF h8 m0 (fun u hu => cut_pr hp card m u hu) f o hγ (κ := 2 * H * δ) (by positivity) fun s s' e e' k l => by
    have : rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ - rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ =
      (rr b ε P hor c R₀ N f o m 1 e s k γ - rc b ε P hor c R₀ N f o m e s k γ) * rr b ε P hor c R₀ N f o m 1 e' s' l γ +
        rc b ε P hor c R₀ N f o m e s k γ * (rr b ε P hor c R₀ N f o m 1 e' s' l γ - rc b ε P hor c R₀ N f o m e' s' l γ) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a1 := mul_le_mul (near s e k) (r1 s' e' l) (norm_nonneg _) δ0.le
    have a2 := mul_le_mul (r2 s e k) (near s' e' l) (norm_nonneg _) H0
    linarith
  rw [dist_zero_right]
  refine bd.trans_lt ?_
  rw [← hS]
  have e1 : δ * (2 * (S * (2 * H) + 1)) = x := div_mul_cancel₀ _ dp.ne'
  nlinarith

/-- **`Item0`** -/
theorem item0_of [Countable (Lab' b ε P hor d J c R₀ N)] [IsFiniteMeasure (Interface.law b ε P hor d J c R₀ N)]
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N)
    (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.linked) :
    Item0 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) f o cs a ρ τ := by
  intro g hg
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  have card : (Fintype.card Bool : ℝ) ≤ 8 := by simp; norm_num
  set μ := Interface.law b ε P hor d J c R₀ N with hμ
  obtain ⟨H, H0, hH⟩ := rr_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp f o
  have Vm (e : Link d) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) := Vc_meas hD h₂ (hT 1) (f e) u hu
  have cm (m) (e : Link d) (s) (k : Fin (m^2)) : AEStronglyMeasurable (rc b ε P hor c R₀ N f o m e s k) μ := by
    refine AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const
    refine (Vm e _ (ct_mem (dc J (lft J (m^2) k)) (rawk J m 1 s k))).congr (ae_of_all _ fun γ => ?_)
    exact (Vt_in _ (ct_mem _ _) γ).symm
  have rm (m) (e : Link d) (s) (k : Fin (m^2)) : AEStronglyMeasurable (rr b ε P hor c R₀ N f o m 1 e s k) μ :=
    (Vm e _ (pt_mem (Jpos J) _ _ _ _)).sub aestronglyMeasurable_const
  have um (m s s') (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) : AEStronglyMeasurable (uu b ε P hor c R₀ N ρ τ a m s s' k l α e e') μ := hs m _ _ _ _
  have am (m) (α : Lab' b ε P hor d J c R₀ N) (i j) : AEStronglyMeasurable (fun γ => aw b ε P hor c R₀ N ρ τ a f o m α γ i j) μ := by
    unfold aw avB
    simp only [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul_const ?_ _
    refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
    split_ifs
    · exact (um m s s' k l α _ _).mul ((cm m _ s k).mul (cm m _ s' l))
    · exact aestronglyMeasurable_const
  have em (m) : AEStronglyMeasurable (er b ε P hor c R₀ N ρ τ a f o m) μ := by
    unfold er avB
    simp only [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul_const ?_ _
    exact Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun e _ => Finset.aestronglyMeasurable_fun_sum _ fun e' _ => Finset.aestronglyMeasurable_fun_sum _ fun α _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
        (um m s s' k l α e e').mul (((rm m e s k).mul (rm m e' s' l)).sub ((cm m e s k).mul (cm m e' s' l)))
  -- bound of one weight by the rows of a bound r
  have awb (m : ℕ) (m0 : 0 < m) (α : Lab' b ε P hor d J c R₀ N) (i j : Link d × Fin J) {γ : HB d J} (hγ : γ ∈ Tz d J) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
      (hx : ∀ s (k : Fin (m^2)), dc J (lft J (m^2) k) = i.2 → ‖rc b ε P hor c R₀ N f o m i.1 s k γ‖ ≤ x)
      (hy : ∀ s (k : Fin (m^2)), dc J (lft J (m^2) k) = j.2 → ‖rc b ε P hor c R₀ N f o m j.1 s k γ‖ ≤ y) :
      ‖aw b ε P hor c R₀ N ρ τ a f o m α γ i j‖ ≤ F α.1 * (x * y) := by
    refine avB_le fun s s' => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (uu_sum (a := a) h8 m0 (fun u hu => cut_pr hp card m u hu) s s' α i.1 j.1 hγ) (mul_nonneg x0 y0))
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    split_ifs with hh
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hx s k hh.1) (hy s' l hh.2) (norm_nonneg _) x0) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (mul_nonneg x0 y0)
  have cH {m : ℕ} (e : Link d) (s) (k : Fin (m^2)) {γ : HB d J} (hγ : γ ∈ Tz d J) : ‖rc b ε P hor c R₀ N f o m e s k γ‖ ≤ H := by
    unfold rc; rw [Vt_in _ (ct_mem _ _)]; exact hH _ _ e γ hγ
  -- limits
  have uW (z : Link d × Fin J) (x : Ac d) : |(fun x => q.u x z.1 ^ 2) x| ≤ 4 := by
    have o1 : onLink z.1 x ≤ 1 := (Finset.single_le_sum (f := fun i => onLink i x) (fun i _ => onLink_nn i x) (Finset.mem_univ z.1)).trans (onLink_sum x)
    have u2 := (q.u_le x z.1).trans (by linarith : _ ≤ (2:ℝ))
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (q.u x z.1)]
  have Bz (z : Link d × Fin J) := bz_int q h₂ hD h hm hloc h9 hν hδ hC hp hT hE hF h8 (uW z) f o one_pos one_pos z
  have L1 : Tendsto (fun m : ℕ => ∑ z : Link d × Fin J, ∫ γ, bz b ε P hor c R₀ N (fun x => q.u x z.1 ^ 2) f o m 1 1 z γ ∂μ) atTop
      (𝓝 ((J86S.Events.bareTotal (events P J c R₀ N q h₂) f o : ℝ) : ℂ)) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Link d × Fin J)) fun z _ => (Bz z).2.2
    have e : ((J86S.Events.bareTotal (events P J c R₀ N q h₂) f o : ℝ) : ℂ) =
        ∑ z : Link d × Fin J, ((∫ γ, evz P J c R₀ N q h₂ (fun x => q.u x z.1 ^ 2) f o z γ ∂μ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl fun (z : Link d × Fin J) _ => integral_congr_ae (ae_of_all _ fun γ => bare_evz q h₂ f o z γ)
    rw [e]; exact this
  set S : ℝ := (Fintype.card (Link d))^2 * (∑ α : Lab' b ε P hor d J c R₀ N, F α.1) with hS
  have S0 : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ => hF α.1)
  have eb (m : ℕ) (m0 : 0 < m) : ∀ᵐ γ ∂μ, ‖er b ε P hor c R₀ N ρ τ a f o m γ‖ ≤ S * (H*H + H*H) := by
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    refine er_bd hF h8 m0 (fun u hu => cut_pr hp card m u hu) f o hγ (by positivity) fun s s' e e' k l => ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hH _ _ e γ hγ) (hH _ _ e' γ hγ) (norm_nonneg _) H0) (mul_le_mul (cH e s k hγ) (cH e' s' l hγ) (norm_nonneg _) H0)
  have L2 : Tendsto (fun m : ℕ => ∫ γ, er b ε P hor c R₀ N ρ τ a f o m γ ∂μ) (atTop ⊓ 𝓟 {m | J ∣ m}) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop ⊓ 𝓟 {m | J ∣ m}) (F := fun m γ => er b ε P hor c R₀ N ρ τ a f o m γ) (f := fun _ => 0)
      (fun _ => S * (H*H + H*H)) (Eventually.of_forall em) (((eventually_gt_atTop 0).filter_mono inf_le_left).mono eb) (integrable_const _)
      (er_lim q h₂ hD h hm hloc h9 hν hδ hC hp hT hE F hF h8 f o)
    simpa using this
  have g2 : 0 < g / 2 := half_pos hg
  have E1 := (Metric.tendsto_nhds.1 L1) _ g2
  have E2 := eventually_inf_principal.1 ((Metric.tendsto_nhds.1 L2) _ g2)
  filter_upwards [E1, E2, eventually_gt_atTop 0] with m h1 h2 m0 hd
  have h2 := h2 hd
  refine ⟨_, ⟨fun α ω i j => aw b ε P hor c R₀ N ρ τ a f o m α ω i j, fun α i _ j _ => ⟨am m α i j, ?_⟩, rfl⟩, ?_⟩
  · filter_upwards [goods_ae h₂ hD h hm, RQ.law_ae b ε P hor d J c R₀ N] with γ gd hγ r hr
    have row (i : Link d × Fin J) (s) (k : Fin (m^2)) (hk : dc J (lft J (m^2) k) = i.2) : ‖rc b ε P hor c R₀ N f o m i.1 s k γ‖ ≤ r i := by
      unfold rc
      rw [hk]
      have cm := ctime_mem i.2 (rawk J m 1 s k)
      have := row_bound q h₂ hD h hm hloc h9 hν hδ hC gd f o hr i.1 i.2 (s := ctime i.2 (rawk J m 1 s k) - (i.2:ℕ)) ⟨by linarith [cm.1], by linarith [cm.2]⟩
      rwa [add_sub_cancel] at this
    have key := awb m m0 α i j hγ (hr.nn i) (hr.nn j) (row i) (row j)
    rw [Fin.prod_univ_two]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hr.nn i) (hr.nn j)))
    exact le_mul_of_one_le_left (hF α.1) hc
  -- the identity of the means
  have ai (α : Lab' b ε P hor d J c R₀ N) : Integrable (fun γ => J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ)) μ := by
    unfold J86S.aa
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    refine Integrable.of_bound (am m α i j) (F α.1 * (H*H)) ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact awb m m0 α i j hγ H0 H0 (fun s k _ => cH i.1 s k hγ) (fun s k _ => cH j.1 s k hγ)
  have ei : Integrable (er b ε P hor c R₀ N ρ τ a f o m) μ := Integrable.of_bound (em m) _ (eb m m0)
  have h1' (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0 γ) μ :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l
  have h2' (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0 γ ∂μ =
      ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0 γ ∂μ := by
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI m s s' e e' k l]
  have T : T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 0 = (∑ z : Link d × Fin J, ∫ γ, bz b ε P hor c R₀ N (fun x => q.u x z.1 ^ 2) f o m 1 1 z γ ∂μ).re +
      (∫ γ, ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ) ∂μ).re + (∫ γ, er b ε P hor c R₀ N ρ τ a f o m γ ∂μ).re := by
    unfold T4
    simp only [← hμ, h2']
    rw [avB_int h1', ← Complex.add_re, ← Complex.add_re]
    congr 1
    have i1 : Integrable (fun γ => ∑ z : Link d × Fin J, bz b ε P hor c R₀ N (fun x => q.u x z.1 ^ 2) f o m 1 1 z γ) μ := integrable_finset_sum _ fun z _ => (Bz z).1 m
    have i2 : Integrable (fun γ => ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ)) μ := integrable_finset_sum _ fun α _ => ai α
    rw [← integral_finset_sum _ fun z _ => (Bz z).1 m, ← integral_add i1 i2]
    refine Eq.trans ?_ (integral_add (i1.add i2) ei)
    refine integral_congr_ae ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact zero_split hD h₂ F hF ao av hq hev m0 hd f o hγ
  have M : (J86S.Scope.series inferInstance).mean (path b ε P hor d J c R₀ N q h₂).ℙ (fun α ω => J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α ω)) =
      (∫ γ, ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ) ∂μ).re := by
    unfold J86S.Scope.mean
    congr 1
    exact integral_congr_ae (ae_of_all _ fun γ => tsum_fintype _)
  rw [T, ← M]
  rw [dist_eq_norm] at h1
  rw [dist_zero_right] at h2
  have k1 := (Complex.abs_re_le_norm _).trans h1.le
  have k2 := (Complex.abs_re_le_norm _).trans h2.le
  rw [Complex.sub_re, Complex.ofReal_re] at k1
  linarith [(abs_le.1 k1).2, (abs_le.1 k2).2]

/-! ### the actual model -/
omit hD h hm hloc h9 hν hδ hC hp hT hE hF h8 in
theorem nE_gr : FH.V84S.Gr (d := d) (J := J) 1 fun γ : HB d J => ((1 + nE γ.1 : ℝ) : ℂ) := by
  have e (γ : HB d J) : (nE γ.1 : ℝ) = cn (fun _ => 1) Set.univ γ := by
    unfold cn; simp [nE]
  refine ⟨?_, 1, zero_le_one, fun γ => ?_⟩
  · simp only [e]
    exact Complex.measurable_ofReal.comp ((cn_meas _ MeasurableSet.univ).const_add _)
  · have : (0:ℝ) ≤ 1 + nE γ.1 := by positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this, one_mul, pow_one]
end FH.V84KB

namespace FH.V84KB
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Item0 ItemB)
open FH.C86Q.Wire (H9T)
open FH.Q84.Need (cutO cutV)
open FH.V84KW

set_option maxHeartbeats 1000000 in
/-- `Item0` and `ItemB` for `coupA`, family ro3, ve3, slots (0,e), any bound F with `LDom` -/
theorem item0B {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (Cs δ₀ : ℝ), 0 ≤ Cs → 0 ≤ δ₀ →
        H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀ →
      ∀ (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), 1 ≤ cs.linked →
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      Item0 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs
        (fun e => (0,e)) (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) ∧
      ItemB (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ f o := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := FH.K8.supply hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := FH.K9.evLoc hD c hc A hA
  refine ⟨max R₁ (max R₂ R₃),h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF h8 f o cs hcs
  simp only [max_le_iff] at hR
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  obtain ⟨h,HK⟩ := H1 R₀ hR.1
  have sp := H2 R₀ hR.2.1 ε b P hor d J e0 hσ hτ hd h4 N hN he
  haveI := sp.prob
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have card : max (8:ℝ) (Fintype.card Bool) ≤ 8 := by simp; norm_num
  have hp (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 :=
    RQ.probes_up card (FH.W13.Phys.cut_probes p0 (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)
  have k (m u hu) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m u hu) N hN he
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  have lq := FH.W14.coupA_local b ε hor d h₂
  have tT (m u hu) := FH.V84KF.tameT_of (k m u hu)
  have z0 : ∀ t : Bool, 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ J := fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩
  have hE : Integrable (fun γ : HB d J => (1 + FH.W13.Phys.nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N) := by
    have := FH.V84KF.intT hD h₂ (tT 1 _ z0) hτ (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp 1 _ z0⟩ hτ (k 1 _ z0))) sp.zeff (by norm_num) (nE_gr (d := d) (J := J))
    exact this.re
  refine ⟨item0_of _ h₂ hD he sp.mom (sp.loc _ h₂ lq) h9 hc.n.1 hδ hC p0 tT hE F hF h8 f o sl.ao sl.av lq
    (H3 R₀ hR.2.2 ε b P hor d J e0 hσ hd h4 N hN he) (fun m u hu α v => ?_) (fun m s s' e e' k' l => ?_) cs hcs,
    itemB_of _ h₂ hD he sp.mom (sp.loc _ h₂ lq) h9 hc.n.1 hδ hC p0 tT hE F hF h8 f o⟩
  · refine ((RQ.measuredO (k m u hu) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have o' := k m _ (u4_mem J m s s' k' l)
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp m _ (u4_mem J m s s' k' l)⟩ hτ o')) (RQ.law_okT hτ o').1
      (hp m _ (u4_mem J m s s' k' l)).ordm (hp m _ (u4_mem J m s s' k' l)).ord (by norm_num) _ _ _ 0

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **term 1 of H.13 at the call sites** -/
theorem s0 (hD : D.Good) : NeedAt rk b cst hor (S0 (D := D)) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := item0B hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    (H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o cs hk.2.2.2.2).1⟩

/-- **the squares at the call sites** -/
theorem sb (hD : D.Good) : NeedAt rk b cst hor (SB (D := D)) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := item0B hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    (H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o cs hk.2.2.2.2).2⟩
end FH.V84KB
#print axioms FH.V84KB.s0
#print axioms FH.V84KB.sb
#print axioms FH.V84KB.itemB_of
#print axioms FH.V84KB.item0_of
