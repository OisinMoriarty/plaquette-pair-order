/-
V84S_Disc. (H19) and (H22) under the effective law at a fixed number of bins.
CONDITIONAL on `Q84.Need.Request` (open, group A of H.13 (modules W13_*, W13L_*)).
* `close3`, `close4`: the binned effective derivatives are as near to the
  exact third derivative and to beta * chiF as η allows, for all fine bins;
* `split4`: the binned fourth derivative is the mean of a true square S*S
  with S purely imaginary, plus the eleven joining terms.
-/
import FH.V84S_Exact
import FH.V84S_Swap
import FH.V84R_Phase
import FH.V84Z_Orders
import FH.Q84_NeedUse

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84J

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}

theorem Jpos (J : ℕ) [NeZero J] : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
theorem u3_mem (J m : ℕ) [NeZero J] (s s' : Bool) (k : ℕ) (r) : 0 ≤ u3 J m s s' k r ∧ u3 J m s s' k r ≤ J := by
  unfold u3; split <;> exact pt_mem (Jpos J) _ _ _ _
theorem u4_mem (J m : ℕ) [NeZero J] (s s' : Bool) (k l : ℕ) (r) : 0 ≤ u4 J m s s' k l r ∧ u4 J m s s' k l r ≤ J := by
  unfold u4; split <;> exact pt_mem (Jpos J) _ _ _ _

variable (b ε P hor d J c R₀ ρ τ N) in
/-- effective jet with the slopes cut into m² bins -/
def eb (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Jet (Coord Bool (Pl d) (Fin (m^2) × E)) :=
  effJ b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N

variable (b ε P hor c R₀ ρ τ N) in
/-- binned effective third derivative, divided by Z_per -/
def disc3 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (l : Link d → E) (m : ℕ) : ℂ :=
  avB fun s s' => ∑ e, ∑ k : Fin (m^2), con (p3 (f e) (l e) k) ![0,-(o e:ℂ),1,-(o e:ℂ)]
    (eb b ε P hor d J c R₀ ρ τ N m (u3 J m s s' k) (u3_mem J m s s' k)) / (Zeff b ε P hor d J c R₀ N : ℂ)

variable (b ε P hor c R₀ ρ τ N) in
/-- binned effective fourth derivative, divided by Z_per -/
def disc4 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) : ℂ :=
  avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), con (p4 (f e) (f e') (a e) (a e') k l)
    ![0,-(o e:ℂ),0,-(o e':ℂ)] (eb b ε P hor d J c R₀ ρ τ N m (u4 J m s s' k l) (u4_mem J m s s' k l)) /
      (Zeff b ε P hor d J c R₀ N : ℂ)

theorem avB_norm {g : Bool → Bool → ℂ} {C : ℝ} (h : ∀ s s', ‖g s s'‖ ≤ C) : ‖avB g‖ ≤ C := by
  unfold avB
  rw [norm_div, show ‖(4:ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
  simp only [Fintype.sum_bool]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith [h true true, h true false, h false true, h false false]
theorem avB_sub (g g' : Bool → Bool → ℂ) : avB g - avB g' = avB fun s s' => g s s' - g' s s' := by
  unfold avB; simp only [Finset.sum_sub_distrib]; ring
theorem avB_sum {ι : Type*} (S : Finset ι) (g : ι → Bool → Bool → ℂ) :
    avB (fun s s' => ∑ i ∈ S, g i s s') = ∑ i ∈ S, avB (g i) := by
  unfold avB; simp only [Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.sum_div]
theorem avB_div (g : Bool → Bool → ℂ) (z : ℂ) : avB (fun s s' => g s s' / z) = avB g / z := by
  unfold avB; simp only [Fintype.sum_bool]; ring

theorem row_size {F : Type} {f : HI.Site d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (r : Bool) (q) :
    ‖V84Z.row (E := F) f r q‖ ≤ K := by
  rcases q with ⟨t',y⟩ | e
  · simp only [V84Z.row]
    split_ifs
    · rw [Complex.norm_real]; exact hf _
    · rw [norm_zero]; linarith
  · simp [V84Z.row]; linarith
theorem ptest_size {M : ℕ} (k : Fin M) (i : E) (q) : ‖ptest (d := d) k i q‖ ≤ 1 := by
  rcases q with _ | e
  · simp [ptest]
  · simp only [ptest]
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]; exact zero_le_one

/-- the residual of all bins of one bond, order three -/
theorem res3 (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) (m : ℕ) (s s' : Bool)
    {f : HI.Site d → ℝ} {a K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (ha : |a| ≤ K) (i : E) :
    ‖∑ k : Fin (m^2), con (p3 f i k) ![0,-(a:ℂ),1,-(a:ℂ)] (zb D ε μ d J Op (bin J (m^2)) (u3 J m s s' k)) -
      ∑ k : Fin (m^2), con (p3 f i k) ![0,-(a:ℂ),1,-(a:ℂ)] (eb b ε P hor d J c R₀ ρ τ N m (u3 J m s s' k)
        (u3_mem J m s s' k))‖ ≤ K^2 * (η * Zeff b ε P hor d J c R₀ N) := by
  have K0 : 0 ≤ K := by linarith
  rw [← Finset.sum_sub_distrib]
  simp only [← con_sub]
  have := h.three.use (bins (J := J) (m^2)) (fun k => u3 J m s s' k) (fun k => u3_mem J m s s' k)
    (p := fun k => p3 f i k) (o := fun _ => ![0,-(a:ℂ),1,-(a:ℂ)]) (M := ![1,K,1,K])
    (by intro j; fin_cases j <;> simp [K0])
    (by
      intro k j q
      fin_cases j
      · exact ptest_size k i q
      · exact row_size hK hf false q
      · simp [p3]
      · exact row_size hK hf true q)
    (by intro k j; fin_cases j <;> simp [ha])
    (by
      intro k
      refine ⟨rfl, fun _ => rfl, fun l e hl => ?_⟩
      exact if_neg fun q => hl (congrArg Prod.fst q))
    (by intro k q; rfl) (by intro k e; exact ⟨rfl, rfl⟩)
  refine (norm_sum_le _ _).trans (this.trans (le_of_eq ?_))
  have hp : ∏ i, (![1,K,1,K] : Fin 4 → ℝ) i = K^2 := by simp [Fin.prod_univ_four]; ring
  rw [hp]

/-- the same at order four -/
theorem res4 (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) (m : ℕ) (s s' : Bool)
    {f g : HI.Site d → ℝ} {a a' K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (hg : ∀ x, |g x| ≤ K)
    (ha : |a| ≤ K) (ha' : |a'| ≤ K) (i j : E) :
    ‖∑ k : Fin (m^2), ∑ l : Fin (m^2), con (p4 f g i j k l) ![0,-(a:ℂ),0,-(a':ℂ)]
        (zb D ε μ d J Op (bin J (m^2)) (u4 J m s s' k l)) -
      ∑ k : Fin (m^2), ∑ l : Fin (m^2), con (p4 f g i j k l) ![0,-(a:ℂ),0,-(a':ℂ)]
        (eb b ε P hor d J c R₀ ρ τ N m (u4 J m s s' k l) (u4_mem J m s s' k l))‖ ≤
      K^2 * (η * Zeff b ε P hor d J c R₀ N) := by
  have K0 : 0 ≤ K := by linarith
  simp only [← Finset.sum_sub_distrib, ← con_sub]
  have := h.four.use (bins (J := J) (m^2)) (fun k l => u4 J m s s' k l) (fun k l => u4_mem J m s s' k l)
    (p := fun k l => p4 f g i j k l) (o := fun _ _ => ![0,-(a:ℂ),0,-(a':ℂ)]) (M := ![1,K,1,K])
    (by intro j; fin_cases j <;> simp [K0])
    (by
      intro k l r q
      fin_cases r
      · exact ptest_size k i q
      · exact row_size hK hf false q
      · exact ptest_size l j q
      · exact row_size hK hg true q)
    (by intro k l r; fin_cases r <;> simp [ha, ha'])
    (by
      intro k l
      refine ⟨rfl, fun _ => rfl, fun k' e hl => ?_⟩
      exact if_neg fun q => hl (congrArg Prod.fst q))
    (by
      intro k l
      refine ⟨rfl, fun _ => rfl, fun k' e hl => ?_⟩
      exact if_neg fun q => hl (congrArg Prod.fst q)) (by intro k l e; exact ⟨rfl, rfl⟩)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans
    (this.trans (le_of_eq ?_)))
  have hp : ∏ i, (![1,K,1,K] : Fin 4 → ℝ) i = K^2 := by simp [Fin.prod_univ_four]; ring
  rw [hp]

theorem Request.Zpos (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) :
    0 < Zeff b ε P hor d J c R₀ N := (h.sharp (fun _ => 0) (fun _ => ⟨le_rfl, (Jpos J).le⟩)).1

/-- **(H19), effective side against the exact third derivative.** The error
does not see the number of bins. -/
theorem close3 (hD : D.Good) (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) {l : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) {γ : ℝ} (hγ : 0 < γ) (r₀ : ℝ) :
    ∀ᶠ m : ℕ in atTop, |(disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re -
      pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N *
        V84.third D ⟨r₀, ε, d, D.τ*J, μ⟩ f o| ≤ 2 * Nn d * (K^2 * η) + γ := by
  have hZ := Request.Zpos h
  set Z := Zeff b ε P hor d J c R₀ N
  let X (m : ℕ) (e : Link d) : ℂ := avB fun s s' => ∑ k : Fin (m^2), con (p3 (f e) (l e) k)
    ![0,-(o e:ℂ),1,-(o e:ℂ)] (zb D ε μ d J Op (bin J (m^2)) (u3 J m s s' k))
  have hx : Tendsto (fun m => (∑ e, X m e / Z).re) atTop (𝓝 (pf (D.τ*J) (two (Hmu D d ε μ)) / Z *
      V84.third D ⟨r₀, ε, d, D.τ*J, μ⟩ f o)) := by
    have hp := pf_pos (two_herm (Hmu_herm D d ε μ)) (D.τ*J)
    have e0 : pf (D.τ*J) (two (Hmu D d ε μ)) / Z * V84.third D ⟨r₀, ε, d, D.τ*J, μ⟩ f o =
        (∑ e, ((D.τ*J : ℝ) : ℂ) * (gexp (D.τ*J) (two (Hmu D d ε μ)) *
          V84.tri (rowop (f e) (o e)) (Op (l e))).trace / Z).re := by
      unfold V84.third
      rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hl, rowop_field]
      unfold HI.gib
      rw [Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.re_ofReal_mul]
      field_simp
    rw [e0]
    exact (Complex.continuous_re.tendsto _).comp (tendsto_finset_sum _ fun e _ =>
      (exact3 (ε := ε) (μ := μ) (d := d) Op hD (f e) (o e) (l e)).div_const _)
  have hr (m : ℕ) : ‖∑ e, X m e / Z - disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m‖ ≤ 2 * Nn d * (K^2 * η) := by
    have e1 : disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m = ∑ e, (avB fun s s' => ∑ k : Fin (m^2),
        con (p3 (f e) (l e) k) ![0,-(o e:ℂ),1,-(o e:ℂ)]
          (eb b ε P hor d J c R₀ ρ τ N m (u3 J m s s' k) (u3_mem J m s s' k))) / (Z:ℂ) := by
      unfold disc3
      rw [avB_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← avB_div]
      simp only [Finset.sum_div]; rfl
    rw [e1, ← Finset.sum_sub_distrib, ← V84.cardL]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K^2*η) fun e _ => ?_).trans
      (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ])))
    rw [← sub_div, avB_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_le_iff₀ hZ, mul_assoc]
    exact avB_norm fun s s' => res3 h m s s' hK (hf e) (ho e) (l e)
  filter_upwards [(Metric.tendsto_atTop.mp hx γ hγ).choose_spec |> fun q => eventually_atTop.mpr ⟨_, q⟩] with m hm
  rw [Real.dist_eq] at hm
  have h1 := (Complex.abs_re_le_norm _).trans (hr m)
  rw [Complex.sub_re] at h1
  have t := abs_sub_le (disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re (∑ e, X m e / (Z:ℂ)).re
    (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * V84.third D ⟨r₀, ε, d, D.τ*J, μ⟩ f o)
  rw [abs_sub_comm] at h1
  linarith

theorem corr_sum {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} (hY : Herm Y) (β : ℝ) {ι : Type*} [Fintype ι] (F : ι → Matrix n n ℂ) :
    ∑ i, ∑ j, ∫ u in (0:ℝ)..β, V84J.corr β Y (F i) (F j) u = ∫ u in (0:ℝ)..β, V84J.corr β Y (∑ i, F i) (∑ i, F i) u := by
  have hc := fun i j => (corr_cont hY β (F i) (F j)).intervalIntegrable (μ := volume) 0 β
  have h2 : ∀ i, ∑ j, ∫ u in (0:ℝ)..β, V84J.corr β Y (F i) (F j) u =
      ∫ u in (0:ℝ)..β, ∑ j, V84J.corr β Y (F i) (F j) u := fun i =>
    (intervalIntegral.integral_finset_sum fun j _ => hc i j).symm
  simp only [h2]
  rw [← intervalIntegral.integral_finset_sum fun i _ =>
    (continuous_finset_sum _ fun j _ => corr_cont hY β _ _).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun u _ => ?_
  change ∑ i, ∑ j, V84J.corr β Y _ _ u = V84J.corr β Y _ _ u
  unfold V84J.corr FH.V84T.hz
  simp only [Finset.mul_sum, Finset.sum_mul, trace_sum]
  exact Finset.sum_comm

/-- **(H22), effective side against β chi_F.** -/
theorem close4 (hD : D.Good) (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) {a : Link d → E} (ha : ∀ e, Op (a e) = Je D.bF e) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, |(disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m).re -
      pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N *
        ((D.τ*J) * chiF (D.τ*J) (two (Hmu D d ε μ)) (HI.FW D (Wfld f o)))| ≤ (2 * Nn d)^2 * (K^2 * η) + γ := by
  have hZ := Request.Zpos h
  have hY := two_herm (Hmu_herm D d ε μ)
  set Z := Zeff b ε P hor d J c R₀ N
  let X (m : ℕ) (e e' : Link d) : ℂ := avB fun s s' => ∑ k : Fin (m^2), ∑ l : Fin (m^2),
    con (p4 (f e) (f e') (a e) (a e') k l) ![0,-(o e:ℂ),0,-(o e':ℂ)]
      (zb D ε μ d J Op (bin J (m^2)) (u4 J m s s' k l))
  have hx : Tendsto (fun m => (∑ e, ∑ e', X m e e' / Z).re) atTop (𝓝 (pf (D.τ*J) (two (Hmu D d ε μ)) / Z *
      ((D.τ*J) * chiF (D.τ*J) (two (Hmu D d ε μ)) (HI.FW D (Wfld f o))))) := by
    have hp := (pf_pos hY (D.τ*J)).ne'
    have e0 : pf (D.τ*J) (two (Hmu D d ε μ)) / Z *
        ((D.τ*J) * chiF (D.τ*J) (two (Hmu D d ε μ)) (HI.FW D (Wfld f o))) =
        (∑ e, ∑ e', ((D.τ*J : ℝ) : ℂ) * (∫ u in (0:ℝ)..(D.τ*J), V84J.corr (D.τ*J) (two (Hmu D d ε μ))
          (sym (rowop (f e) (o e)) (Op (a e))) (sym (rowop (f e') (o e')) (Op (a e'))) u) / Z).re := by
      have e2 : (∑ i, sym (rowop (f i) (o i)) (Op (a i))) = HI.FW D (Wfld f o) := by
        unfold HI.FW sym
        simp [Finset.smul_sum, ha, rowop_field]
      simp only [← Finset.sum_div, ← Finset.mul_sum]
      rw [corr_sum hY (D.τ*J) (fun i => sym (rowop (f i) (o i)) (Op (a i))), e2, Complex.div_ofReal_re,
        Complex.re_ofReal_mul, ← corr_chi hY]
      field_simp
    rw [e0]
    exact (Complex.continuous_re.tendsto _).comp (tendsto_finset_sum _ fun e _ => tendsto_finset_sum _ fun e' _ =>
      (exact4 (ε := ε) (μ := μ) (d := d) Op hD (f e) (f e') (o e) (o e') (a e) (a e')).div_const _)
  have hr (m : ℕ) : ‖∑ e, ∑ e', X m e e' / Z - disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m‖ ≤
      (2 * Nn d)^2 * (K^2 * η) := by
    have e1 : disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m = ∑ e, ∑ e', (avB fun s s' => ∑ k : Fin (m^2),
        ∑ l : Fin (m^2), con (p4 (f e) (f e') (a e) (a e') k l) ![0,-(o e:ℂ),0,-(o e':ℂ)]
          (eb b ε P hor d J c R₀ ρ τ N m (u4 J m s s' k l) (u4_mem J m s s' k l))) / (Z:ℂ) := by
      unfold disc4
      rw [avB_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [avB_sum]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [← avB_div]
      simp only [Finset.sum_div]; rfl
    rw [e1, ← Finset.sum_sub_distrib, ← V84.cardL]
    simp only [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card (Link d) * (K^2*η)) fun e _ =>
      (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K^2*η) fun e' _ => ?_).trans
      (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ])))).trans
      (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]; ring)))
    rw [← sub_div, avB_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_le_iff₀ hZ, mul_assoc]
    exact avB_norm fun s s' => res4 h m s s' hK (hf e) (hf e') (ho e) (ho e') (a e) (a e')
  filter_upwards [(Metric.tendsto_atTop.mp hx γ hγ).choose_spec |> fun q => eventually_atTop.mpr ⟨_, q⟩] with m hm
  rw [Real.dist_eq] at hm
  have h1 := (Complex.abs_re_le_norm _).trans (hr m)
  rw [Complex.sub_re] at h1
  have t := abs_sub_le (disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m).re (∑ e, ∑ e', X m e e' / (Z:ℂ)).re
    (pf (D.τ*J) (two (Hmu D d ε μ)) / Z * ((D.τ*J) * chiF (D.τ*J) (two (Hmu D d ε μ)) (HI.FW D (Wfld f o))))
  rw [abs_sub_comm] at h1
  linarith
end FH.V84S
#print axioms FH.V84S.close3
#print axioms FH.V84S.close4
