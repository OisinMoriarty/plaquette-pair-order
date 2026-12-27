/-
I7_Item. `V84K.Item6` and `V84K.Item7` (terms 7 and 8 of H.13: a connected triple and one row R).
The row is taken at the time of its bin moved into the closed unit cell of the bin (`K9.ctime`); then the weights are of the
class `J86S.Fixed` with one R leg (`K9.row_bound`), and 1 ≤ cs.linked suffices. The change of the time costs an error which
tends to 0 at almost every history (`K9.osc`, from (H12)) and is bounded on T (`vt_bd`), so its mean is below any γ > 0.
`Item7` follows by the exchange of the two pairs (`I6.item_76`).
  item6, item7   for `coupA`, `ro3`, `ve3`        s6, s7   `NeedAt rk b cst hor S6`, `S7`   s6U, s7U   the same for all constants
-/
import FH.I7_Rep
import FH.I6_Swap
import FH.V84K_LiftH
import FH.K8_Supply
open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I7
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need
open FH.K8 (dc dc_mem on_lab avB_int)
open FH.K9 (Vt Goods ctime ucell rawk)
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ} {E : Type} [Fintype E]
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

/-- the two notations for the cell of a bin -/
theorem dc_ucell {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (l : Fin (m^2)) : ((dc J (lft J (m^2) l) : Fin J) : ℕ) = ucell J m l := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
  obtain ⟨h0,h1⟩ := FH.K9.bin_cell hJ hm hd (l:ℕ)
  have lt := FH.K9.ucell_lt hJ hm hd l.isLt
  have p : (0:ℝ) < (J:ℝ)/((m^2:ℕ):ℝ) := by
    have : (0:ℝ) < J := by exact_mod_cast hJ
    positivity
  have e : ⌊lft J (m^2) l⌋₊ = ucell J m l := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h0)).2 ⟨h0,by linarith⟩
  change min ⌊lft J (m^2) l⌋₊ (J-1) = _
  rw [e]; omega

/-- the row is bounded on T, uniformly in the time -/
theorem vt_bd [Fintype (Lab' b ε P hor d J c R₀ N)] (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ)
    (h8 : LDom b ε P hor d J c R₀ N 8 F) (f : HI.Site d → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ ∈ Tz d J, ∀ u : ℝ, ‖Vt b ε P hor J c R₀ N f u γ‖ ≤ K := by
  let p : Fin 4 → Coord Unit (Pl d) Empty → ℂ := fun _ => V84Z.row f ()
  obtain ⟨C,C0,hC⟩ := probes_bound p ((List.finRange 4).filter (· ∈ ({1} : Finset (Fin 4))))
  let M : ℝ := ∑ α : Lab' b ε P hor d J c R₀ N, |F α.1|
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ t, ∑ x, ‖p 1 (.inl (t,x))‖ * 6) + C * M,by positivity,fun γ hγ u => ?_⟩
  by_cases hu : 0 ≤ u ∧ u ≤ J
  swap
  · unfold Vt; rw [dif_neg hu, norm_zero]; positivity
  rw [FH.K9.Vt_in _ hu]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold V84Z.rd
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (dens_le _ _ γ t x) (norm_nonneg _)
  · refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ C0)
    have hp : Interface.Probes b ε hor d J (Readout.sample (fun _ : Unit => u) fun _ => hu) (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) 8 :=
      RQ.probes_up (by simp) (FH.W13.Phys.sample_probes (FH.B86T.Phys.none_probes b ε hor d J (B := 8) (by norm_num)) (fun _ : Unit => u) fun _ => hu)
    unfold Jet.mass
    refine (Finset.sum_le_sum fun v _ => (congrArg norm (on_lab _ _ _ γ v)).le.trans (norm_sum_le _ _)).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun α _ => (h8.dom _ _ _ hp α.1 γ hγ ∅).trans (le_abs_self _)

theorem vt_meas (hD : D.Good) (h₂ : 2 ≤ d)
    (hB : ∀ (k : Fin J) (s : ℝ) (x : HI.Site d), 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ : HB d J => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (Interface.law b ε P hor d J c R₀ N))
    (f : HI.Site d → ℝ) (u : ℝ) : AEStronglyMeasurable (fun γ => Vt b ε P hor J c R₀ N f u γ) (Interface.law b ε P hor d J c R₀ N) := by
  by_cases hu : 0 ≤ u ∧ u ≤ J
  · obtain ⟨k,s,hs,rfl⟩ := FH.K9.cell_of hu
    simp only [FH.K9.Vt_cell hD h₂ k hs]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun x _ => (hB k s x hs.1 hs.2).const_mul _)
  · have : (fun γ => Vt b ε P hor J c R₀ N f u γ) = fun _ => 0 := by funext γ; exact dif_neg hu
    rw [this]; exact aestronglyMeasurable_const

variable (b ε P hor c R₀ N) in
/-- the row at the time of the bin -/
def Ga (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (γ : HB d J) (e : Link d) (s : Bool) (l : Fin (m^2)) : ℂ :=
  Vt b ε P hor J c R₀ N (f e) (FH.V84S.pt J m 1 s l) γ - o e
variable (b ε P hor c R₀ N) in
/-- the row at the time moved into the cell of the bin -/
def Gc (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (γ : HB d J) (e : Link d) (s : Bool) (l : Fin (m^2)) : ℂ :=
  Vt b ε P hor J c R₀ N (f e) (ctime (ucell J m l) (rawk J m 1 s l)) γ - o e

theorem sub_gen {K : Type} [Fintype K] (p : Bool → K → K → Prop) (v : Bool → Bool → K → K → ℂ) (g g' : Bool → K → ℂ) :
    (avB fun s s' => ∑ k, ∑ l, if p s k l then v s s' k l * g s' l else 0) - (avB fun s s' => ∑ k, ∑ l, if p s k l then v s s' k l * g' s' l else 0) =
      avB fun s s' => ∑ k, ∑ l, if p s k l then v s s' k l * (g s' l - g' s' l) else 0 := by
  unfold avB
  rw [← sub_div]
  simp only [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem ww3_sub (m : ℕ) (G G' : Link d → Bool → Fin (m^2) → ℂ) (α : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (i j y) :
    ww3 b ε P hor c R₀ N ρ τ a m G α γ i j y - ww3 b ε P hor c R₀ N ρ τ a m G' α γ i j y =
      ww3 b ε P hor c R₀ N ρ τ a m (fun e s l => G e s l - G' e s l) α γ i j y :=
  sub_gen (fun s k l => Fit3 J m s k l i j y) (fun s s' k l => v3 b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 γ) (G j.1) (G' j.1)

theorem ww3_meas {m : ℕ}
    (hs : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    {G : HB d J → Link d → Bool → Fin (m^2) → ℂ} (hG : ∀ e s l, AEStronglyMeasurable (fun γ => G γ e s l) (Interface.law b ε P hor d J c R₀ N))
    (α : Lab' b ε P hor d J c R₀ N) (i j) (y) :
    AEStronglyMeasurable (fun γ => ww3 b ε P hor c R₀ N ρ τ a m (G γ) α γ i j y) (Interface.law b ε P hor d J c R₀ N) := by
  unfold ww3 avB
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
  split_ifs
  · exact (hs _ _ _ _).mul (hG _ _ _)
  · exact aestronglyMeasurable_const

section sums
variable {α : Type*} (B : J86.Book d J α)
theorem aav_sub (x : α) (f : Link d → HI.Site d → ℝ) (K K' : Link d × Fin J → Link d × Fin J → J86.Cell d J → ℂ) :
    J86S.aav B x f K - J86S.aav B x f K' = J86S.aav B x f fun i j y => K i j y - K' i j y := by
  unfold J86S.aav
  simp only [← Finset.sum_sub_distrib, mul_sub]

/-- total of the row -/
def tot (J : ℕ) (f : Link d → HI.Site d → ℝ) : ℝ := ∑ j : Link d × Fin J, ∑ i : Link d × Fin J, ∑ y : J86.Cell d J, |f i.1 y.1|
theorem tot_nn (f : Link d → HI.Site d → ℝ) : 0 ≤ tot J f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem aav_le (x : α) (f : Link d → HI.Site d → ℝ) {K : Link d × Fin J → Link d × Fin J → J86.Cell d J → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j y, ‖K i j y‖ ≤ M) : ‖J86S.aav B x f K‖ ≤ tot J f * M := by
  have t (i j y) : ‖(f i.1 y.1 : ℂ) * K i j y‖ ≤ |f i.1 y.1| * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h i j y) (abs_nonneg _)
  have p (i : Link d × Fin J) (y : J86.Cell d J) : 0 ≤ |f i.1 y.1| * M := mul_nonneg (abs_nonneg _) hM
  unfold J86S.aav tot
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => t i j y).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => p i y))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Finset.sum_nonneg fun y _ => p i y))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => p i y))
end sums

section total
variable [Fintype (Lab' b ε P hor d J c R₀ N)] (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)

variable (ρ τ a) in
/-- the sum over the functions -/
def Sa (f : Link d → HI.Site d → ℝ) (m : ℕ) (G : Link d → Bool → Fin (m^2) → ℂ) (γ : HB d J) : ℂ :=
  ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aav (book F hF) α f (ww3 b ε P hor c R₀ N ρ τ a m G α γ)

/-- total mass -/
def Wt3 (f : Link d → HI.Site d → ℝ) : ℝ := ∑ α : Lab' b ε P hor d J c R₀ N, tot J f * F α.1

theorem Sa_le (f : Link d → HI.Site d → ℝ) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (G : Link d → Bool → Fin (m^2) → ℂ) {γ : HB d J} (hγ : γ ∈ Tz d J) {B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ e s l, ‖G e s l‖ ≤ B) : ‖Sa ρ τ a F hF f m G γ‖ ≤ Wt3 F f * B := by
  refine (norm_sum_le _ _).trans ?_
  unfold Wt3
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [mul_assoc]
  exact aav_le _ _ _ (mul_nonneg (hF _) B0) fun i j y => ww3_le F h8 hm hp B0 α i j y hγ fun s' l _ => h _ _ _

theorem Sa_meas (f : Link d → HI.Site d → ℝ) {m : ℕ}
    (hs : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    {G : HB d J → Link d → Bool → Fin (m^2) → ℂ} (hG : ∀ e s l, AEStronglyMeasurable (fun γ => G γ e s l) (Interface.law b ε P hor d J c R₀ N)) :
    AEStronglyMeasurable (fun γ => Sa ρ τ a F hF f m (G γ) γ) (Interface.law b ε P hor d J c R₀ N) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun α _ => ?_
  unfold J86S.aav
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun y _ => (ww3_meas hs hG α i j y).const_mul _

theorem Sa_sub (f : Link d → HI.Site d → ℝ) (m : ℕ) (G G' : Link d → Bool → Fin (m^2) → ℂ) (γ : HB d J) :
    Sa ρ τ a F hF f m G γ - Sa ρ τ a F hF f m G' γ = Sa ρ τ a F hF f m (fun e s l => G e s l - G' e s l) γ := by
  unfold Sa
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aav_sub]
  congr 1
  funext i j y
  exact ww3_sub m _ _ α γ i j y
end total

/-- dominated convergence along the multiples of J, in the form used here -/
theorem dct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (J : ℕ) {X : ℕ → Ω → ℂ} {B : ℝ}
    (hX : ∀ m, AEStronglyMeasurable (X m) μ) (hb : ∀ m, 0 < m → ∀ᵐ ω ∂μ, ‖X m ω‖ ≤ B)
    (hl : ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → ∀ᶠ m : ℕ in atTop, J ∣ m → ‖X m ω‖ < r) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ ω, X m ω ∂μ‖ < g := by
  have key : Tendsto (fun m => ∫ ω, X m ω ∂μ) (atTop ⊓ 𝓟 {m | J ∣ m}) (𝓝 (∫ _, (0:ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) (Eventually.of_forall hX)
      (((eventually_gt_atTop 0).filter_mono inf_le_left).mono hb) (integrable_const _) ?_
    filter_upwards [hl] with ω h
    rw [Metric.tendsto_nhds]
    intro r hr
    rw [eventually_inf_principal]
    exact (h r hr).mono fun m h' hd => by simpa using h' hd
  have := (Metric.tendsto_nhds.1 key) g hg
  rw [eventually_inf_principal] at this
  exact this.mono fun m h hd => by simpa using h hd

attribute [local irreducible] Sa Wt3

set_option maxHeartbeats 1000000 in
/-- **`Item6`** from locality, the localized norm, continuity at the integer times, integrability and measurability -/
theorem item6_of [Countable (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (hD : D.Good)
    (he : EarlierT b ε P hor d J c R₀ A N) (hmom : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N)
    {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    (hprob : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hp : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (hB : ∀ (k : Fin J) (s : ℝ) (x : HI.Site d), 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ : HB d J => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 6) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.linked) :
    Item6 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) f o cs a ρ τ := by
  intro g hg
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  let 𝓁 := Interface.law b ε P hor d J c R₀ N
  let W : ℝ := Wt3 F f
  have W0 : 0 ≤ W := by unfold W Wt3; exact Finset.sum_nonneg fun α _ => mul_nonneg (tot_nn f) (hF _)
  have Gam (m : ℕ) (e s l) : AEStronglyMeasurable (fun γ => Ga b ε P hor c R₀ N f o m γ e s l) 𝓁 :=
    (vt_meas hD h₂ hB _ _).sub aestronglyMeasurable_const
  have Gcm (m : ℕ) (e s l) : AEStronglyMeasurable (fun γ => Gc b ε P hor c R₀ N f o m γ e s l) 𝓁 :=
    (vt_meas hD h₂ hB _ _).sub aestronglyMeasurable_const
  have hTz : ∀ᵐ γ ∂𝓁, γ ∈ Tz d J := RQ.law_ae b ε P hor d J c R₀ N
  -- one bound for all rows
  choose K K0 hK using fun e => vt_bd F h8 (f e)
  let Kt : ℝ := ∑ e, (K e + |o e|)
  have Kt0 : 0 ≤ Kt := Finset.sum_nonneg fun e _ => add_nonneg (K0 e) (abs_nonneg _)
  have row {γ : HB d J} (hγ : γ ∈ Tz d J) (e : Link d) (u : ℝ) : ‖Vt b ε P hor J c R₀ N (f e) u γ - o e‖ ≤ Kt := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add_right (hK e γ hγ u) _).trans
      (Finset.single_le_sum (f := fun e => K e + |o e|) (fun e _ => add_nonneg (K0 e) (abs_nonneg _)) (Finset.mem_univ e))
  have small : ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ γ, (Sa ρ τ a F hF f m (Ga b ε P hor c R₀ N f o m γ) γ - Sa ρ τ a F hF f m (Gc b ε P hor c R₀ N f o m γ) γ) ∂𝓁‖ < g := by
    refine dct J (B := W * (Kt + Kt)) (fun m => (Sa_meas F hF f (hs m) (Gam m)).sub (Sa_meas F hF f (hs m) (Gcm m))) (fun m hm => ?_) ?_ hg
    · filter_upwards [hTz] with γ hγ
      rw [Pi.sub_apply, Sa_sub]
      exact Sa_le F hF f h8 hm (hp m) _ hγ (add_nonneg Kt0 Kt0) fun e s l => (norm_sub_le _ _).trans (add_le_add (row hγ _ _) (row hγ _ _))
    · filter_upwards [hTz, FH.K9.goods_ae (h₂ := h₂) hD he hmom, FH.K9.closed_ae (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N)] with γ hγ hg' hcl
      intro r hr
      have r0 : 0 < r / (2 * (W+1)) := by positivity
      filter_upwards [eventually_all.2 fun e => FH.K9.osc q h₂ hD he hmom hloc h9 hν hδ hC hg' hcl (f e) r0, eventually_gt_atTop 0] with m h1 hm h2
      rw [Pi.sub_apply, Sa_sub]
      refine (Sa_le F hF f h8 hm (hp m) _ hγ r0.le fun e s l => ?_).trans_lt ?_
      · have := h1 e h2 1 le_rfl s l l.isLt
        unfold Ga Gc
        rwa [sub_sub_sub_cancel_right]
      · change W * _ < r
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  filter_upwards [small, eventually_gt_atTop 0] with m hsm hm hd
  have iA : Integrable (fun γ => Sa ρ τ a F hF f m (Ga b ε P hor c R₀ N f o m γ) γ) 𝓁 :=
    (integrable_const (W * Kt)).mono' (Sa_meas F hF f (hs m) (Gam m)) (hTz.mono fun γ hγ => Sa_le F hF f h8 hm (hp m) _ hγ Kt0 fun e s l => row hγ _ _)
  have iC : Integrable (fun γ => Sa ρ τ a F hF f m (Gc b ε P hor c R₀ N f o m γ) γ) 𝓁 :=
    (integrable_const (W * Kt)).mono' (Sa_meas F hF f (hs m) (Gcm m)) (hTz.mono fun γ hγ => Sa_le F hF f h8 hm (hp m) _ hγ Kt0 fun e s l => row hγ _ _)
  refine ⟨_,⟨fun α ω i j y => ww3 b ε P hor c R₀ N ρ τ a m (Gc b ε P hor c R₀ N f o m ω) α ω i j y,
    fun α i _ j _ y _ => ⟨ww3_meas (hs m) (Gcm m) α i j y,?_⟩,rfl⟩,?_⟩
  · filter_upwards [hTz, FH.K9.goods_ae (h₂ := h₂) hD he hmom] with ω hω hg'
    intro r hr
    have hr0 : 0 ≤ r j := hr.nn j
    have w := ww3_le (a := a) (G := Gc b ε P hor c R₀ N f o m ω) F h8 hm (hp m) hr0 α i j y hω fun s' l hl => by
      have cu : (ucell J m l : ℝ) = ((j.2 : Fin J) : ℕ) := by rw [← dc_ucell hm hd l, hl]
      obtain ⟨c0,c1⟩ := FH.K9.ctime_mem (ucell J m l) (rawk J m 1 s' l)
      rw [cu] at c0 c1
      have := FH.K9.row_bound q h₂ hD he hmom hloc h9 hν hδ hC hg' f o hr j.1 j.2
        (s := ctime (ucell J m l) (rawk J m 1 s' l) - ((j.2 : Fin J) : ℕ)) ⟨by linarith,by linarith⟩
      rwa [add_sub_cancel] at this
    rw [Fin.prod_univ_one]
    refine w.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hF α.1) hc) hr0)
  -- T4 is the integral of S (Ga)
  have h1 (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 6 γ)
      (Interface.law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l
  have h2 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 6 γ
      ∂Interface.law b ε P hor d J c R₀ N = ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 6 γ
      ∂Interface.law b ε P hor d J c R₀ N := by
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI m s s' e e' k l]
  have h3 : T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 6 = (∫ γ, Sa ρ τ a F hF f m (Ga b ε P hor c R₀ N f o m γ) γ ∂𝓁).re := by
    unfold T4
    simp only [h2]
    rw [avB_int h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hTz] with γ hγ
    unfold Sa
    refine Eq.trans ?_ (six_eq F hF ao av hq hev hden hm hd f (Ga b ε P hor c R₀ N f o m γ) hγ)
    simp only [i4_six hD h₂]
    rfl
  have h4 : (J86S.Scope.series inferInstance).mean (path b ε P hor d J c R₀ N q h₂).ℙ (fun α ω => J86S.aav (book F hF) α f
      (fun i j y => ww3 b ε P hor c R₀ N ρ τ a m (Gc b ε P hor c R₀ N f o m ω) α ω i j y)) = (∫ γ, Sa ρ τ a F hF f m (Gc b ε P hor c R₀ N f o m γ) γ ∂𝓁).re := by
    unfold J86S.Scope.mean
    congr 1
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    unfold Sa
    exact tsum_fintype _
  rw [h3]
  refine le_trans ?_ (add_le_add_right h4.symm.le g)
  have h5 := hsm hd
  rw [integral_sub iA iC] at h5
  have h6 := (Complex.re_le_norm _).trans h5.le
  rw [Complex.sub_re] at h6
  linarith

/-- **`Item6` and `Item7` for the actual model**: couplings `coupA`, family `ro3`, `ve3`, slots a e = (0,e), any bound F with
`LDom`, from `EarlierT` and (H12) at the retained histories; the only demand on the costs is 1 ≤ cs.linked -/
theorem item6 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (Cs δ₀ : ℝ), 0 ≤ Cs → 0 ≤ δ₀ →
      H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀ →
      ∀ (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), 1 ≤ cs.linked →
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      Item6 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs
        (fun e => (0,e)) (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := V84K.denLoc hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := FH.K9.evLoc hD c hc A hA
  obtain ⟨R₄,h4',H4⟩ := FH.K8.supply hD c hc A hA
  refine ⟨max (max R₁ R₄) (max R₂ R₃),(h1.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF h8 f o cs hcs
  simp only [max_le_iff] at hR
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  obtain ⟨h,HK⟩ := H1 R₀ hR.1.1
  have S := H4 R₀ hR.1.2 ε b P hor d J e0 hσ hτ hd h4 N hN he
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have card : max (8:ℝ) (Fintype.card Bool) ≤ 8 := by simp; norm_num
  have hp (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 :=
    RQ.probes_up card (FH.W13.Phys.cut_probes p0 (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)
  have k (m u hu) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m u hu) N hN he
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  have lc := FH.W14.coupA_local b ε hor d h₂
  refine item6_of _ h₂ F hF hD he S.mom (S.loc _ h₂ lc) h9 hc.n.1 hδ hC S.prob sl.ao sl.av lc
    (H3 R₀ hR.2.2 ε b P hor d J e0 hσ hd h4 N hN he)
    (H2 R₀ hR.2.1 ε b P hor d J e0 hσ hd h4 N hN he) h8 hp (fun m u hu α v => ?_)
    (fun k' s x s0 s1 => FH.V84KF.B_measT hD h₂ (fun u hu => FH.V84KF.tameT_of (k 1 u hu)) k' s x s0 s1) f o (fun m s s' e e' k' l => ?_) cs hcs
  · refine ((RQ.measuredO (k m u hu) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have o' := k m _ (u4_mem J m s s' k' l)
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp m _ (u4_mem J m s s' k' l)⟩ hτ o')) (RQ.law_okT hτ o').1
      (hp m _ (u4_mem J m s s' k' l)).ordm (hp m _ (u4_mem J m s s' k' l)).ord (by norm_num) _ _ _ 6

/-! ### the call sites -/
section wire
open FH.V84KW
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **item 6 at the call sites** -/
theorem s6 (hD : D.Good) : NeedAt rk b cst hor (S6 (D := D)) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := item6 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o cs hk.2.2.2.2⟩

/-- **item 7 at the call sites** -/
theorem s7 (hD : D.Good) : NeedAt rk b cst hor (S7 (D := D)) := by
  refine (s6 hD).mono ?_
  intro b ε P hor L J _ _ c R₀ N h₂ B g d cs h
  haveI : Countable (Lab' b ε P hor L J c R₀ N) := lab_countable
  exact FH.I6.item_76 h

omit [FHGR.U.Item3] in
/-- the form asked by `needH13_from`, for the two items -/
theorem s6U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S6 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s6 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
omit [FHGR.U.Item3] in
theorem s7U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S7 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s7 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
end wire
end FH.I7
#print axioms FH.I7.item6_of
#print axioms FH.I7.item6
#print axioms FH.I7.s6
#print axioms FH.I7.s7
#print axioms FH.I7.s6U
#print axioms FH.I7.s7U
