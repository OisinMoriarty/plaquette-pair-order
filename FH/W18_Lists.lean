/-
FH.W18_Lists. **`W16.ListsConf` is proved** (`lists_conf`): the sum over the lists at stage 0 of the probed starting family is the integral of `confJ`
over the valid configurations. Hypotheses beyond the ones asked: `ρ` is measurable in time and bounded (both are fields of `W14.Reduce.Data`);
they are used only to take the vertex factors out of the integral over the histories (`one_conf`), coefficient by coefficient.
`mom_G`: exponential moments of the number of events for ANY list of marks. No axioms, no `sorry`.
-/
import FH.W18_Merge
import FH.W16_Conf
import FH.W13_Need
open MeasureTheory FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13 FH.C FH.R6
open scoped ENNReal
open FHG (er)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W18
open Classical
section moments
open FH.W13.Phys
variable {d J : ℕ} [NeZero d] [NeZero J]
theorem nE_G (l : List (ℝ × Ac d)) (α : FH.PA.KT d) {n : ℕ} (ev : Fin n → EvT d) (t) : nE (FH.PD.hc l α ev t) = n + l.length := by
  have h := (FH.PF.acs_hc l α ev t).length_eq
  unfold acs at h
  simpa [nE] using h
theorem mom_G {P : Params} (hτ : 0 ≤ P.τ) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, er (Real.exp (nE ω.1)) ∂muB P J 0 G ≠ ⊤ := by
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have mH : Measurable fun ω : Hs d => er (Real.exp (nE ω)) := FH.PD.nm_meas fun c => er (Real.exp (c.1:ℝ))
  rw [FH.PF.muL_eq, FH.PF.muL_lint P 0 _ mH]
  have k : ∀ (α : FH.PA.KT d) (n : ℕ), (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J,
      ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P 0 (ω.1.2.2 i)) *
        Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (nE ω))) (FH.PD.hc (unB G) α ev t)) ≤
      er ((Fintype.card (EvT d) * (10 * P.τ * Real.exp 1) * J) ^ n / n.factorial) * er (Real.exp (FH.PF.eB P d J) * Real.exp (unB G).length) := by
    intro α n
    have b : ∀ ev : Fin n → EvT d, (∫⁻ t in AR.Simp n J,
        ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P 0 (ω.1.2.2 i)) *
          Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (nE ω))) (FH.PD.hc (unB G) α ev t)) ≤
        er ((10 * P.τ * Real.exp 1) ^ n * (Real.exp (FH.PF.eB P d J) * Real.exp (unB G).length)) * er ((J:ℝ) ^ n / n.factorial) := by
      intro ev
      refine FH.PF.int_bd J0 _ _ (FH.PD.hc (unB G) α ev) _ fun t => ?_
      have h := FH.PF.dens_le (J := J) hτ (le_refl 0) zero_le_one false (y := 0) (by simp) (unB G) (FH.PF.unB_inr G) α ev t
      have w : ∀ ω : Hs d, ‖wT P false J 0 ω‖ₑ = 1 := fun ω => by rw [FH.HY.w_0]; simp
      rw [w, mul_one] at h
      refine (mul_le_mul_right' h _).trans (le_of_eq ?_)
      have en : Real.exp (nE (FH.PD.hc (unB G) α ev t)) = Real.exp 1 ^ n * Real.exp (unB G).length := by rw [nE_G, ← Real.exp_nat_mul, mul_one, ← Real.exp_add]; push_cast; rfl
      rw [en]
      change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    refine (Finset.sum_le_sum fun ev _ => b ev).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    exact FH.PF.cnst _ n (by positivity) J0 (by positivity)
  refine ne_top_of_le_ne_top ?_ (Finset.sum_le_sum fun α _ => ENNReal.tsum_le_tsum (k α))
  refine ENNReal.sum_ne_top.2 fun α _ => ?_
  rw [ENNReal.tsum_mul_right, FH.R6.exp_sum _ (by positivity)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- every polynomial of degree four in the number of events is integrable -/
theorem four_G {P : Params} (hτ : 0 ≤ P.τ) (G : Finset (MkB d J)) (K a : ℝ) :
    Integrable (fun ω : HB d J => K * (a * (1 + nE ω.1))^4) (muB P J 0 G) := by
  have m : Measurable fun ω : HB d J => Real.exp (nE ω.1) :=
    (FH.PD.nm_meas fun c => Real.exp (c.1:ℝ)).comp measurable_subtype_coe
  have h1 : Integrable (fun ω : HB d J => Real.exp (nE ω.1)) (muB P J 0 G) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_top_iff_ne_top.2 (mom_G hτ G))
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  have m2 : Measurable fun ω : HB d J => K * (a * (1 + (nE ω.1 : ℝ)))^4 :=
    (FH.PD.nm_meas fun c => K * (a * (1 + (c.1:ℝ)))^4).comp measurable_subtype_coe
  refine (h1.const_mul (|K| * a^4 * (24 * Real.exp 1))).mono' m2.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h := Real.pow_div_factorial_le_exp (1 + (nE ω.1 : ℝ)) (by positivity) 4
  have h' : (1 + (nE ω.1 : ℝ))^4 ≤ 24 * (Real.exp 1 * Real.exp (nE ω.1)) := by
    rw [← Real.exp_add]
    have : ((4:ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [this] at h
    linarith
  rw [norm_mul, norm_pow, norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 + (nE ω.1:ℝ)), Even.pow_abs (by decide)]
  calc |K| * (a^4 * (1 + (nE ω.1:ℝ))^4) = |K| * a^4 * (1 + (nE ω.1:ℝ))^4 := by ring
    _ ≤ |K| * a^4 * (24 * (Real.exp 1 * Real.exp (nE ω.1))) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

end moments
section jets
variable {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem mul_intJ (A : Jet α) {F : Ω → Jet α} (h : IntJ μ F) : A * intJ μ F = intJ μ fun ω => A * F ω := by
  ext w
  show (A * intJ μ F) w = ∫ ω, (A * F ω) w ∂μ
  simp only [Jet.prod_cf]
  have i1 : ∀ u v : Slot α, Integrable (fun ω => if Slot.sep u v ∧ Slot.merge u v = w then A u * F ω v else 0) μ := fun u v => by
    split_ifs
    · exact (h v).const_mul _
    · exact integrable_zero _ _ _
  rw [integral_finset_sum _ fun u _ => integrable_finset_sum _ fun v _ => i1 u v]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finset_sum _ fun v _ => i1 u v]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact (integral_const_mul _ _).symm
  · simp
theorem int_mul (A : Jet α) {F : Ω → Jet α} (h : IntJ μ F) : IntJ μ fun ω => A * F ω := fun w => by
  simp only [Jet.prod_cf]
  refine integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun v _ => ?_
  split_ifs
  · exact (h v).const_mul _
  · exact integrable_zero _ _ _
theorem int_ite {p : Ω → Prop} (hp : MeasurableSet {ω | p ω}) {F : Ω → Jet α} (h : IntJ μ F) : IntJ μ fun ω => Jet.base (if p ω then 1 else 0) * F ω := fun w => by
  simp only [Jet.base_mul]
  refine ((h w).indicator hp).congr (Filter.Eventually.of_forall fun ω => ?_)
  by_cases c : p ω <;> simp [Set.indicator, c]
theorem base_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) : (Jet.base (∏ i ∈ s, z i) : Jet α) = ∏ i ∈ s, Jet.base (z i) := map_prod (Jet.scalar : ℂ →+* Jet α) z s
theorem weight_zero : FH.C86Z.weight (0 : α → ℂ) 0 = 1 := by
  have h := FH.C86Z.weight_add (0 : α → ℂ) 0 0
  have l : linear (0 : α → ℂ) = 0 := by have := linear_add (0 : α → ℂ) 0; simpa using this
  unfold FH.C86Z.weight; rw [l, Jet.exp_eq, Jet.exp_zero, mul_one]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero]; rfl
theorem weight_sum {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) : FH.C86Z.weight (∑ i ∈ s, f i) 0 = ∏ i ∈ s, FH.C86Z.weight (f i) 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, weight_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, FH.C86Z.weight_add, ih]
end jets
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
/-- the part of the probed factor that belongs to a configuration -/
def pcJ (ω : (Ysy b ε hor d).Ω) : Jet (Coord T (Pl d) E) :=
  FH.C86Z.weight (exposure fun t x => ((C86B.failedQ b ε hor ω x (u t) : ℝ) : ℂ)) 0 * W16.vertJ b ε hor d τ ω
theorem expo_add (f g : T → Pl d → ℂ) : (exposure (fun t x => f t x + g t x) : Coord T (Pl d) E → ℂ) = exposure f + exposure g := by
  funext i; rcases i with ⟨t, x⟩ | e
  · rfl
  · exact (add_zero (0:ℂ)).symm
theorem expo_sum {ι : Type*} (s : Finset ι) (f : ι → T → Pl d → ℂ) : (exposure (fun t x => ∑ i ∈ s, f i t x) : Coord T (Pl d) E → ℂ) = ∑ i ∈ s, exposure (f i) := by
  funext i; rw [Finset.sum_apply]; rcases i with ⟨t, x⟩ | e
  · rfl
  · exact (Finset.sum_const_zero).symm
theorem hist_eq (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (ω : (Ysy b ε hor d).Ω) (γ : HB d J) :
    W16.histJ b ε hor d J ρ u ω γ = FH.C86Z.weight (exposure fun t x => ((C86B.failedQ b ε hor ω x (u t) : ℝ) : ℂ)) 0 * Interface.wholeJ d J (Readout.sample u hu) ρ γ := by
  unfold W16.histJ Interface.wholeJ pathJ
  have e : (exposure (fun t x => (((((vl γ.1 x (u t)).n : ℝ) + C86B.failedQ b ε hor ω x (u t) : ℝ)) : ℂ)) : Coord T (Pl d) E → ℂ) =
      exposure (fun t x => ((C86B.failedQ b ε hor ω x (u t) : ℝ) : ℂ)) + exposure (fun t x => (Readout.sample (J := J) u hu).read t fun u => ((vl γ.1 x u).n : ℝ)) := by
    rw [← expo_add]; congr 1; funext t x
    show _ = ((C86B.failedQ b ε hor ω x (u t) : ℝ) : ℂ) + (((vl γ.1 x (u t)).n : ℝ) : ℂ)
    push_cast; ring
  rw [e, FH.C86Z.weight_add]
  exact (congrArg _ (mul_assoc _ _ _)).trans (mul_left_comm _ _ _)
/-- the configuration factors multiply over the components -/
theorem pc_fam (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) :
    ∏ i, pcJ b ε hor d τ u (al ω i) = pcJ b ε hor d τ u (be ω) := by
  unfold pcJ; rw [Finset.prod_mul_distrib]; congr 1
  · rw [← weight_sum, ← expo_sum]; congr 2; funext t x
    rw [failed_fam b ε hor d J hZ h x (hu t).1 (hu t).2]; push_cast; rfl
  · exact (prod_time ω fun s v => eventJ (factor b ε hor d 0 v) (τ s v) 0).symm
/-- the integrand of a list is the product of the scalar coefficients and the probed factors -/
theorem list_eq (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (c : Cst) (R₀ : ℝ) {n : ℕ} (A : Fin n → (init b ε P hor d J c.κ).ι) (θ : ∀ i, ((init b ε P hor d J c.κ).lab (A i)).Θ) (γ : HB d J) (s) :
    Junction.listF b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A θ γ s =
      (∏ i, (if cfg b ε hor d J (A i).1 (θ i).1.1 then f0 b ε P hor d J c.κ (A i).1 γ.1 (θ i).1.1 (turn 1) else 0)) *
        (Interface.wholeJ d J (Readout.sample u hu) ρ γ * ∏ i, pcJ b ε hor d τ u (θ i).1.1) s := by
  have e0 : FH.C86Z.expJ ((Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0).on Finset.univ γ (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) = 1 := by
    have : (Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0).on Finset.univ γ (Junction.marksOf b ε P hor d J c R₀ 0 A θ) = 0 := by
      funext w; exact tsum_empty (β := Empty)
    rw [this, Jet.exp_eq, Jet.exp_zero]
  have e1 : ∀ i, ((Junction.famJN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0).lab (A i)).val γ (Junction.marksOf b ε P hor d J c R₀ 0 A θ) (θ i).1 (θ i).2 =
      Jet.base (if cfg b ε hor d J (A i).1 (θ i).1.1 then f0 b ε P hor d J c.κ (A i).1 γ.1 (θ i).1.1 (turn 1) else 0) * pcJ b ε hor d τ u (θ i).1.1 := fun i => rfl
  unfold Junction.listF
  rw [e0, mul_one, Finset.prod_congr rfl fun i _ => e1 i, Finset.prod_mul_distrib, ← base_prod, mul_left_comm, Jet.base_mul]
/-- the law of the labels does not see the kernels -/
theorem pi_re {M : PM} {g : ℝ} (ext : M.Cb → M.Hist → ML M → M.Ext) (ker : ℝ → M.Cb → ML M → M.Ext → Measure M.Hist) (adm : ℝ → M.Cb → M.Ext → Prop) (F : Fam M g) {n : ℕ} (A : Fin n → F.ι) (G : (∀ i, (F.lab (A i)).Θ) → ℂ) :
    ∫ θ, G θ ∂Measure.pi (fun i => ((famR ext ker adm F).lab (A i)).π) = ∫ θ, G θ ∂Measure.pi fun i => (F.lab (A i)).π := rfl
section conf
variable {b ε P hor d J ρ τ u}
/-- the bare probed factor is integrable for every list of marks -/
theorem whole_int {r : Readout J T} {σ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ} (hp : Interface.Probes b ε hor d J r ρ σ B) (hτ : 0 ≤ P.τ) (G : Finset (MkB d J)) :
    IntJ (muB P J 0 G) (Interface.wholeJ d J r ρ) := fun s => by
  refine (four_G hτ G (3 * Real.exp 1) (4*B*(2 * J * Fintype.card (Pl d) + 4))).mono' (FH.W13.Phys.whole_meas hp s).aestronglyMeasurable ?_
  filter_upwards [FH.C86B.closed_muB (J := J) P G] with γ hγ
  exact (Finset.single_le_sum (f := fun s => ‖Interface.wholeJ d J r ρ γ s‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ s)).trans (FH.W13.Phys.whole_mass hp hγ.closes)
theorem veto_ms (ω : (Ysy b ε hor d).Ω) : MeasurableSet {γ : HB d J | veto b ε hor d J γ.1 ω} :=
  (measurable_subtype_coe.prodMk measurable_const) (veto_jm b ε hor)
/-- `confJ`, coefficient by coefficient -/
theorem one_conf (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) {σ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ} (hp : Interface.Probes b ε hor d J (Readout.sample u hu) ρ σ B) (hτ : 0 ≤ P.τ) (ω : (Ysy b ε hor d).Ω) (s) :
    W16.confJ b ε P hor d J ρ τ u ω s = oneF b ε P hor d J 0 (turn 1) (fun ω γ => (Interface.wholeJ d J (Readout.sample u hu) ρ γ * pcJ b ε hor d τ u ω) s) ω := by
  have i1 : IntJ (muB P J 0 (mkB b ε hor d J (ω, false))) fun γ => Jet.base (if veto b ε hor d J γ.1 ω then 1 else 0) * W16.histJ b ε hor d J ρ u ω γ := by
    refine int_ite (veto_ms ω) ?_
    rw [show W16.histJ b ε hor d J ρ u ω = _ from funext fun γ => hist_eq b ε hor d J ρ u hu ω γ]
    exact int_mul _ (whole_int hp hτ _)
  unfold W16.confJ oneF
  rw [mul_intJ _ i1, Jet.base_mul]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  dsimp only
  rw [← Jet.base_mul, hist_eq b ε hor d J ρ u hu]; unfold pcJ
  have q : ∀ v z w x : Jet (Coord T (Pl d) E), v * (z * (w * x)) = z * (x * (w * v)) := fun v z w x => by ring
  exact congrFun (q _ _ _ _) s
end conf
/-- **`W16.ListsConf`** -/
theorem lists_conf (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) (hτ : 0 ≤ P.τ) {B : ℝ} (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hm : ∀ a e, Measurable fun s => ρ s a e) (c : Cst) (R₀ : ℝ) :
    W16.ListsConf b ε P hor d J ρ τ u c R₀ := by
  intro hu hi
  have hp : Interface.Probes b ε hor d J (Readout.sample u hu) ρ (fun _ _ _ => 0) (max (max B 1) (Fintype.card T)) :=
    FH.W13.Phys.sample_probes (r := FH.C86Q.noRead J) ⟨le_max_right _ _, fun _ _ a _ _ => by simp, fun _ _ _ t => t.elim, fun s a => (ho s a).trans (le_max_left _ _), hm,
      fun s v => by simp only [norm_zero, Finset.sum_const_zero]; positivity, fun _ _ => measurable_const⟩ u hu
  funext s
  let H : ∀ n : ℕ, (Fin n → (Ysy b ε hor d).Ω) → HB d J → ℂ := fun n ω γ => (Interface.wholeJ d J (Readout.sample u hu) ρ γ * ∏ i, pcJ b ε hor d τ u (ω i)) s
  let H₁ : (Ysy b ε hor d).Ω → HB d J → ℂ := fun ω γ => (Interface.wholeJ d J (Readout.sample u hu) ρ γ * pcJ b ε hor d τ u ω) s
  have e1 : (fun ω => W16.confJ b ε P hor d J ρ τ u ω s) = oneF b ε P hor d J 0 (turn 1) H₁ := funext fun ω => one_conf hu hp hτ ω s
  have M := merge_gen b ε P hor d J hD 0 (turn 1) H H₁ (fun n Z hZ ω h γ => congrFun (congrArg (fun q : Jet (Coord T (Pl d) E) => Interface.wholeJ d J (Readout.sample u hu) ρ γ * q) (pc_fam b ε hor d J τ u hu hZ h)) s) (e1 ▸ hi s)
  show _ = ∫ ω in {ω | Valid true ω}, W16.confJ b ε P hor d J ρ τ u ω s ∂(Ysy b ε hor d).ref J
  rw [e1, ← M]
  show (∑' n, Junction.lenJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 n s) = _
  refine tsum_congr fun n => ?_
  unfold Junction.lenJ; rw [Jet.base_mul]; congr 1
  rw [← lists_gen b ε P hor d J hD.τpos c.κ 0 (FH.PC.A25S_of b hD hε P hor d J hd c.κ) (turn 1) (H n)]
  refine tsum_congr fun A => ?_
  beta_reduce
  by_cases p : Pairwise fun i j => Disjoint ((Junction.famN b ε P hor d J c R₀ 0).lab (A i)).S ((Junction.famN b ε P hor d J c R₀ 0).lab (A j)).S
  · have p' : Pairwise fun i j => Disjoint ((F0B b ε P hor d J c.κ 0).lab (A i)).S ((F0B b ε P hor d J c.κ 0).lab (A j)).S := p
    have l : Junction.listJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A = intJ (Measure.pi fun i => ((Junction.famN b ε P hor d J c R₀ 0).lab (A i)).π) fun θ =>
        intJ (muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) (Junction.listF b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A θ) := by
      unfold Junction.listJ; rw [if_pos p]
    rw [l, if_pos p']
    have k : ∀ θ : ∀ i, ((init b ε P hor d J c.κ).lab (A i)).Θ, intJ (muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) (Junction.listF b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A θ) s =
        ∫ γ : HB d J, (∏ i, (if cfg b ε hor d J (A i).1 (θ i).1.1 then f0 b ε P hor d J c.κ (A i).1 γ.1 (θ i).1.1 (turn 1) else 0)) * H n (fun i => (θ i).1.1) γ
          ∂muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ) := fun θ =>
      congrArg (fun F : HB d J → ℂ => ∫ γ, F γ ∂muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) (funext fun γ => list_eq b ε P hor d J ρ τ u hu c R₀ A θ γ s)
    have k1 := congrArg (fun F : (∀ i, ((init b ε P hor d J c.κ).lab (A i)).Θ) → ℂ => ∫ θ, F θ ∂Measure.pi fun i => ((init b ε P hor d J c.κ).lab (A i)).π) (funext k)
    have k2 : intJ (Measure.pi fun i => ((Junction.famN b ε P hor d J c R₀ 0).lab (A i)).π) (fun θ =>
        intJ (muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) (Junction.listF b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A θ)) s =
        ∫ θ, intJ (muB P J 0 (Junction.marksOf b ε P hor d J c R₀ 0 A θ)) (Junction.listF b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A θ) s ∂Measure.pi fun i => ((init b ε P hor d J c.κ).lab (A i)).π := rfl
    rw [k2]
    refine k1.trans ?_
    have m : ∀ θ : ∀ i, ((init b ε P hor d J c.κ).lab (A i)).Θ, Junction.marksOf b ε P hor d J c R₀ 0 A θ = Finset.univ.biUnion fun i => ((F0B b ε P hor d J c.κ 0).lab (A i)).marks (θ i).1 := fun θ => rfl
    dsimp only
    simp only [m]
    exact pi_re _ _ _ (F0B b ε P hor d J c.κ 0) A _
  · have p' : ¬ Pairwise fun i j => Disjoint ((F0B b ε P hor d J c.κ 0).lab (A i)).S ((F0B b ε P hor d J c.κ 0).lab (A j)).S := p
    have l : Junction.listJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0 A = 0 := by unfold Junction.listJ; rw [if_neg p]
    rw [l, if_neg p']; rfl
/-- in the form of the consumer: all hypotheses are fields of `W14.Reduce.Data` -/
theorem lists_conf_data {μ B : ℝ} {O : ℝ → E → Matrix (FH.HI.Fock d × FH.HI.Fock d) (FH.HI.Fock d × FH.HI.Fock d) ℂ} (h : FH.W14.Reduce.Data b ε μ P hor d ρ τ O B) (c : Cst) (R₀ : ℝ) :
    W16.ListsConf b ε P hor d J ρ τ u c R₀ :=
  lists_conf b ε P hor d J ρ τ u h.good h.eps h.four (h.tau ▸ h.good.τpos.le) h.ord h.ordm c R₀
end FH.W18
#print axioms FH.W18.mom_G
#print axioms FH.W18.one_conf
#print axioms FH.W18.lists_conf
#print axioms FH.W18.lists_conf_data
