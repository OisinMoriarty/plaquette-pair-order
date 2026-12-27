/-
V84S_Exact. The sums over bins of the contracted coefficients of the exact
jet `zex` of the model tend to beta * third trace (H19) and to
beta * int corr (H22), as the number m² of bins grows. No hypothesis on group A of H.13 (modules W13_*, W13L_*) enters. In these limits only the coefficients of `zex` occur; that `zex`
is a Taylor jet of a perturbed exponential is not needed.
-/
import FH.V84S_Limit
import FH.V84Z_Density
import FH.Q84_NeedA

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical FH.V84T FH.V84Z FH.V84J FH.W13 FH.W13.Slot FH.C86Z FH.PA FH.Q84.Need

section gen
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}

theorem lord_zero (β : ℝ) {m : ℕ} {A : Fin m → Matrix n n ℂ} {i : Fin m} (h : A i = 0) (t : Fin m → ℝ) :
    lord β Y A t = 0 := by
  unfold lord word tr prodz
  have : (0 : Matrix n n ℂ) ∈ (List.map (fun x => hz Y x.1 x.2) (List.ofFn fun j => (A (srt t j), t (srt t j)))) := by
    rw [List.map_ofFn, List.mem_ofFn]
    refine ⟨(srt t).symm i, ?_⟩
    simp [hz, h]
  rw [List.prod_eq_zero this, mul_zero, trace_zero]

theorem lord_single (β : ℝ) {m : ℕ} (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) (c : Fin m → ℂ) :
    lord β Y (fun i => c i • A i) t = (∏ i, c i) * lord β Y A t := by
  have h := lord_expand (Y := Y) (κ := Unit) β (fun i _ => c i) (fun i _ => A i) t
  simpa using h

variable {δ J : ℝ}

theorem corr_bound (hY : Herm Y) {β : ℝ} (F G : Matrix n n ℂ) :
    ∃ C : ℝ, ∀ t t', t ∈ Set.Ioc 0 β → t' ∈ Set.Ioc 0 β → ‖pairv β Y F G t t'‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := β)).exists_bound_of_continuousOn
    (corr_cont hY β F G).continuousOn
  refine ⟨C, fun t t' h h' => ?_⟩
  rcases lt_or_ge t' t with g | g
  · rw [pairv_gt hY β F G g]; exact hC _ ⟨by linarith, by linarith [h.2, h'.1]⟩
  · rw [pairv_lt hY β F G g]; exact hC _ ⟨by linarith [h'.2, h.1], by linarith⟩

theorem pairv_meas (hY : Herm Y) (β : ℝ) (F G : Matrix n n ℂ) :
    Measurable fun p : ℝ × ℝ => pairv β Y F G p.1 p.2 := by
  have hc := (corr_cont hY β F G).measurable
  have e : (fun p : ℝ × ℝ => pairv β Y F G p.1 p.2) = fun p => if p.2 < p.1 then corr β Y F G (p.1 - p.2)
      else corr β Y F G (p.1 - p.2 + β) := by
    funext p
    split
    · next h => exact pairv_gt hY β F G h
    · next h => exact pairv_lt hY β F G (not_lt.mp h)
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (hc.comp (measurable_fst.sub measurable_snd))
    (hc.comp ((measurable_fst.sub measurable_snd).add_const _))

def leb (β : ℝ) : Measure ℝ := volume.restrict (Set.Ioc 0 β)
instance (β : ℝ) : IsFiniteMeasure (leb β) := by unfold leb; infer_instance

theorem pt_meas (J : ℝ) (m : ℕ) (c : ℝ) (b : Bool) (δ : ℝ) :
    Measurable fun t : ℝ => δ * pt J m c b (ix J (m^2) (t/δ)) :=
  measurable_const.mul ((measurable_from_top (f := fun k : ℕ => pt J m c b k)).comp
    ((ix_meas J _).comp (measurable_id.div_const _)))

theorem three_lim (hY : Herm Y) (hδ : 0 < δ) (hJ : 0 < J) (W O : Matrix n n ℂ) :
    Tendsto (fun m => ∫ t, (avB fun b b' => lord (δ*J) Y ![O, W, 1, W] (t3 δ J m b b' t)) ∂leb (δ*J)) atTop
      (𝓝 ((δ*J : ℝ) * (gexp (δ*J) Y * V84.tri W O).trace)) := by
  have hβ : 0 < δ * J := mul_pos hδ hJ
  obtain ⟨C, hC0, hC⟩ := lord_bound hY (δ*J) ![O, W, 1, W]
  have e : ((δ*J : ℝ) : ℂ) * (gexp (δ*J) Y * V84.tri W O).trace =
      ∫ _t, (gexp (δ*J) Y * V84.tri W O).trace ∂leb (δ*J) := by
    unfold leb
    rw [← intervalIntegral.integral_of_le hβ.le, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  rw [e]
  have mem : ∀ᵐ t ∂leb (δ*J), t ∈ Set.Ioc 0 (δ*J) := ae_restrict_mem measurableSet_Ioc
  have dom (m b b' t) (ht : t ∈ Set.Ioc 0 (δ*J)) : ∀ i, 0 ≤ t3 δ J m b b' t i ∧ t3 δ J m b b' t i ≤ δ*J := by
    intro i
    fin_cases i
    · exact ⟨ht.1.le, ht.2⟩
    · have := pt_mem hJ m 1 b (ix J (m^2) (t/δ))
      exact ⟨mul_nonneg hδ.le this.1, mul_le_mul_of_nonneg_left this.2 hδ.le⟩
    · exact ⟨le_rfl, hβ.le⟩
    · have := pt_mem hJ m 2 b' (ix J (m^2) (t/δ))
      exact ⟨mul_nonneg hδ.le this.1, mul_le_mul_of_nonneg_left this.2 hδ.le⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun m => ?_) (integrable_const _) (fun m => ?_) ?_
  · unfold avB
    refine (integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun b' _ => ?_).div_const 4 |>.aestronglyMeasurable
    refine lord_integrable hY (β := δ*J) (fun i => MB.const _) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact measurable_id
      · exact pt_meas J m 1 b δ
      · exact measurable_const
      · exact pt_meas J m 2 b' δ
    · filter_upwards [mem] with t ht
      have := dom m b b' t ht i
      rw [abs_of_nonneg this.1]; exact this.2
  · filter_upwards [mem] with t ht
    unfold avB
    rw [norm_div, show ‖(4:ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    simp only [Fintype.sum_bool]
    have g := fun b b' => hC _ (dom m b b' t ht)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith [g true true, g true false, g false true, g false false]
  · have hne : ∀ᵐ t ∂leb (δ*J), t ≠ δ*J := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [mem, hne] with t ht h1
    exact three_point hY hδ hJ W O ht.1 (lt_of_le_of_ne ht.2 h1)

theorem four_lim (hY : Herm Y) (hδ : 0 < δ) (hJ : 0 < J) (W I W' I' : Matrix n n ℂ) :
    Tendsto (fun m => ∫ p : ℝ × ℝ, (avB fun b b' => lord (δ*J) Y ![I, W, I', W'] (t4 δ J m b b' p.1 p.2))
        ∂(leb (δ*J)).prod (leb (δ*J))) atTop
      (𝓝 ((δ*J : ℝ) * ∫ u in (0:ℝ)..(δ*J), corr (δ*J) Y (sym W I) (sym W' I') u)) := by
  have hβ : 0 < δ * J := mul_pos hδ hJ
  obtain ⟨C, hC0, hC⟩ := lord_bound hY (δ*J) ![I, W, I', W']
  obtain ⟨B, hB⟩ := corr_bound hY (β := δ*J) (sym W I) (sym W' I')
  have mem : ∀ᵐ t ∂leb (δ*J), t ∈ Set.Ioc 0 (δ*J) := ae_restrict_mem measurableSet_Ioc
  have m1 : ∀ᵐ p ∂(leb (δ*J)).prod (leb (δ*J)), p.1 ∈ Set.Ioc 0 (δ*J) := Measure.quasiMeasurePreserving_fst.ae mem
  have m2 : ∀ᵐ p ∂(leb (δ*J)).prod (leb (δ*J)), p.2 ∈ Set.Ioc 0 (δ*J) := Measure.quasiMeasurePreserving_snd.ae mem
  have ip : Integrable (fun p : ℝ × ℝ => pairv (δ*J) Y (sym W I) (sym W' I') p.1 p.2)
      ((leb (δ*J)).prod (leb (δ*J))) :=
    Integrable.of_bound (C := B) (pairv_meas hY _ _ _).aestronglyMeasurable
      (by filter_upwards [m1, m2] with p h1 h2; exact hB _ _ h1 h2)
  have e : ((δ*J : ℝ) : ℂ) * ∫ u in (0:ℝ)..(δ*J), corr (δ*J) Y (sym W I) (sym W' I') u =
      ∫ p : ℝ × ℝ, pairv (δ*J) Y (sym W I) (sym W' I') p.1 p.2 ∂(leb (δ*J)).prod (leb (δ*J)) := by
    rw [integral_prod_symm _ ip]
    have : ∀ᵐ t' ∂leb (δ*J), ∫ t, pairv (δ*J) Y (sym W I) (sym W' I') t t' ∂leb (δ*J) =
        ∫ u in (0:ℝ)..(δ*J), corr (δ*J) Y (sym W I) (sym W' I') u := by
      filter_upwards [mem] with t' ht
      rw [← pair_inner hY ht.1.le ht.2, intervalIntegral.integral_of_le hβ.le]; rfl
    rw [integral_congr_ae this]
    unfold leb
    rw [← intervalIntegral.integral_of_le hβ.le (f := fun _ => _), intervalIntegral.integral_const,
      sub_zero, Complex.real_smul]
  rw [e]
  have dom (m b b' t t') (ht : t ∈ Set.Ioc 0 (δ*J)) (ht' : t' ∈ Set.Ioc 0 (δ*J)) :
      ∀ i, 0 ≤ t4 δ J m b b' t t' i ∧ t4 δ J m b b' t t' i ≤ δ*J := by
    intro i
    fin_cases i
    · exact ⟨ht.1.le, ht.2⟩
    · have := pt_mem hJ m 1 b (ix J (m^2) (t/δ))
      exact ⟨mul_nonneg hδ.le this.1, mul_le_mul_of_nonneg_left this.2 hδ.le⟩
    · exact ⟨ht'.1.le, ht'.2⟩
    · have := pt_mem hJ m 1 b' (ix J (m^2) (t'/δ))
      exact ⟨mul_nonneg hδ.le this.1, mul_le_mul_of_nonneg_left this.2 hδ.le⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun m => ?_) (integrable_const _) (fun m => ?_) ?_
  · unfold avB
    refine (integrable_finset_sum _ fun b _ => integrable_finset_sum _ fun b' _ => ?_).div_const 4 |>.aestronglyMeasurable
    refine lord_integrable hY (β := δ*J) (fun i => MB.const _) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact measurable_fst
      · exact (pt_meas J m 1 b δ).comp measurable_fst
      · exact measurable_snd
      · exact (pt_meas J m 1 b' δ).comp measurable_snd
    · filter_upwards [m1, m2] with p h1 h2
      have := dom m b b' _ _ h1 h2 i
      rw [abs_of_nonneg this.1]; exact this.2
  · filter_upwards [m1, m2] with p h1 h2
    unfold avB
    rw [norm_div, show ‖(4:ℂ)‖ = 4 by simp, div_le_iff₀ (by norm_num)]
    simp only [Fintype.sum_bool]
    have g := fun b b' => hC _ (dom m b b' _ _ h1 h2)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith [g true true, g true false, g false true, g false false]
  · have hne : ∀ᵐ t ∂leb (δ*J), t ≠ δ*J := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    have hd : ∀ᵐ p ∂(leb (δ*J)).prod (leb (δ*J)), p.1 ≠ p.2 := by
      refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
        ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr ?_
      exact ae_of_all _ fun t => ae_restrict_of_ae (by
        have : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        exact this.mono fun s h => h.symm)
    filter_upwards [m1, m2, hd, Measure.quasiMeasurePreserving_fst.ae hne,
      Measure.quasiMeasurePreserving_snd.ae hne] with p h1 h2 h3 h4 h5
    exact four_point hY hδ hJ W I W' I' h1.1 (lt_of_le_of_ne h1.2 h4) h2.1 (lt_of_le_of_ne h2.2 h5) h3
end gen

/-! ## the model -/
variable {D : Local} {ε μ : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]

/-- one event label in the bin k -/
def ptest {M : ℕ} (k : Fin M) (i : E) : Coord Bool (Pl d) (Fin M × E) → ℂ
  | .inl _ => 0
  | .inr e => if e = (k,i) then 1 else 0

/-- test functions of (H19) and (H22) for given bins -/
def p3 {M : ℕ} (f : HI.Site d → ℝ) (i : E) (k : Fin M) : Fin 4 → Coord Bool (Pl d) (Fin M × E) → ℂ :=
  ![ptest k i, V84Z.row f false, 0, V84Z.row f true]
def p4 {M : ℕ} (f g : HI.Site d → ℝ) (i j : E) (k l : Fin M) : Fin 4 → Coord Bool (Pl d) (Fin M × E) → ℂ :=
  ![ptest k i, V84Z.row f false, ptest l j, V84Z.row g true]

/-- density times of one bin, or of two -/
def u3 (J m : ℕ) (b b' : Bool) (k : ℕ) (r : Bool) : ℝ := if r then pt J m 2 b' k else pt J m 1 b k
def u4 (J m : ℕ) (b b' : Bool) (k l : ℕ) (r : Bool) : ℝ := if r then pt J m 1 b' l else pt J m 1 b k

variable (Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)

/-- the exact jet with bins and given density times; the operators do not depend on time -/
def zb (D : Local) (ε μ : ℝ) (d J : ℕ) [NeZero d] {M : ℕ} (Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)
    (I : Fin M → Set ℝ) (u : Bool → ℝ) : Jet (Coord Bool (Pl d) (Fin M × E)) :=
  zex (model D ε μ d J u (cutM d (fun _ => Op) D I))

theorem bins (m : ℕ) : Bins J m (bin J m) where
  meas := bin_meas _ _
  disj i j h := Set.disjoint_left.mpr fun x hx hy => h (Fin.ext (hx.2.symm.trans hy.2))
  sub k x hx := hx.1

theorem model_cut_ok (hD : D.Good) {M : ℕ} {I : Fin M → Set ℝ} (hI : ∀ k, MeasurableSet (I k)) {u : Bool → ℝ}
    (hu : ∀ r, 0 ≤ u r ∧ u r ≤ J) : (model D ε μ d J u (cutM d (fun _ => Op) D I)).Ok := by
  refine model_ok hD hu fun e i j => ⟨?_, ‖Op e.2 i j‖, fun r => ?_⟩
  · have : (fun r => cutM d (fun _ => Op) D I r e i j) = fun r => if r / D.τ ∈ I e.1 then Op e.2 i j else 0 := by
      funext r; unfold cutM; split <;> rfl
    rw [this]
    exact Measurable.ite ((measurable_id.div_const _) (hI _)) measurable_const measurable_const
  · unfold cutM; split
    · exact le_rfl
    · simp

theorem ev_op {M : ℕ} {I : Fin M → Set ℝ} (u : Bool → ℝ) (k : Fin M) (i : E) (o : ℂ) (r : ℝ) :
    (Kd.ev : Kd Bool).op (model D ε μ d J u (cutM d (fun _ => Op) D I)) (ptest k i) o r =
      (if r / D.τ ∈ I k then (1:ℂ) else 0) • Op i := by
  change ∑ e, ptest (d := d) k i (.inr e) • cutM d (fun _ => Op) D I r e = _
  rw [Finset.sum_eq_single (k,i) (fun e _ h => by simp [ptest, h]) (by simp)]
  unfold cutM ptest
  simp

theorem at_op {M : ℕ} {I : Fin M → Set ℝ} (u : Bool → ℝ) (r : Bool) (f : HI.Site d → ℝ) (a : ℝ) (t : ℝ) :
    (Kd.at r : Kd Bool).op (model D ε μ d J u (cutM d (fun _ => Op) D I)) (V84Z.row f r) (-(a:ℂ)) t = rowop f a := by
  change ∑ y, V84Z.row (E := Fin M × E) f r (.inl (r,y)) • nn2 d ((vP d).symm y) + (-(a:ℂ)) • 1 = _
  unfold rowop
  rw [← (vP d).sum_comp]
  simp [V84Z.row, sub_eq_add_neg]

theorem fit_ev {M : ℕ} (k : Fin M) (i : E) : (Kd.ev : Kd Bool).Fit (ptest (d := d) k i) 0 := ⟨rfl, fun _ => rfl⟩
theorem fit_at {F : Type} (r : Bool) (f : HI.Site d → ℝ) (o : ℂ) :
    (Kd.at r).Fit (V84Z.row (E := F) f r) o := ⟨fun _ => rfl, fun t' x h => by simp [V84Z.row, h]⟩

instance kd_fin {n T X E : Type} [Fintype n] [DecidableEq n] [Fintype T] [Fintype X] [Fintype E]
    (Z : Src n T X E) (k : Kd T) : IsFiniteMeasure (k.ms Z) := by
  cases k <;> unfold Kd.ms <;> infer_instance

/-- sum over the bins of the third order contraction -/
theorem sum3 (hD : D.Good) (m : ℕ) (hm : 0 < m) (b b' : Bool) (f : HI.Site d → ℝ) (a : ℝ) (i : E) :
    ∑ k : Fin (m^2), con (p3 f i k) ![0,-(a:ℂ),1,-(a:ℂ)] (zb D ε μ d J Op (bin J (m^2)) (u3 J m b b' k)) =
      ∫ t, lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, 1, rowop f a] (t3 D.τ J m b b' t) ∂leb (D.τ*J) := by
  have hJ : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hY := two_herm (Hmu_herm D d ε μ)
  have hu (k : ℕ) (r) : 0 ≤ u3 J m b b' k r ∧ u3 J m b b' k r ≤ J := by
    unfold u3; split <;> exact pt_mem hJ _ _ _ _
  have hok (k : Fin (m^2)) := model_cut_ok (ε := ε) (μ := μ) (d := d) Op hD (I := bin J (m^2)) (bin_meas _ _) (hu k)
  let G (k : Fin (m^2)) (t : ℝ) : ℂ := lord (D.τ*J) (two (Hmu D d ε μ))
    ![(if t / D.τ ∈ bin J (m^2) k then (1:ℂ) else 0) • Op i, rowop f a, 1, rowop f a]
    ![t, D.τ * pt J m 1 b k, 0, D.τ * pt J m 2 b' k]
  have one (k : Fin (m^2)) : con (p3 f i k) ![0,-(a:ℂ),1,-(a:ℂ)] (zb D ε μ d J Op (bin J (m^2)) (u3 J m b b' k)) =
      ∫ t, G k t ∂leb (D.τ*J) := by
    unfold zb
    rw [con_zex (hok k) ![.ev, .at false, .no, .at true] _ _ (by
      intro j
      fin_cases j
      · exact fit_ev k i
      · exact fit_at false f _
      · exact fun _ => rfl
      · exact fit_at true f _)]
    have e (r : R4) : lord (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2)))).β
        (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2)))).Y
        (fun j => ((![.ev, .at false, .no, .at true] : Fin 4 → Kd Bool) j).op
          (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2)))) (p3 f i k j)
          ((![0,-(a:ℂ),1,-(a:ℂ)] : Fin 4 → ℂ) j) (V84Z.quad ℝ r j))
        (fun j => ((![.ev, .at false, .no, .at true] : Fin 4 → Kd Bool) j).tm
          (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2)))) (V84Z.quad ℝ r j)) = G k r.1 := by
      change lord (D.τ*J) (two (Hmu D d ε μ)) _ _ = lord (D.τ*J) (two (Hmu D d ε μ)) _ _
      congr 1
      · funext j
        fin_cases j
        · exact ev_op Op _ k i _ _
        · exact at_op Op _ false f a _
        · simp [Kd.op]
        · exact at_op Op _ true f a _
      · funext j
        fin_cases j <;> rfl
    simp only [e]
    unfold nu
    have hp : (((Kd.at false : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2))))).prod
        (((Kd.no : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2))))).prod
          ((Kd.at true : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2))))))).real
        Set.univ = 1 := by simp [Kd.ms, Measure.real]
    refine (integral_fun_fst (μ := leb (D.τ*J)) (ν := (((Kd.at false : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2))))).prod
        (((Kd.no : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2))))).prod
          ((Kd.at true : Kd Bool).ms (model D ε μ d J (u3 J m b b' k) (cutM d (fun _ => Op) D (bin J (m^2)))))))) (G k)).trans ?_
    rw [hp, one_smul]
  have gi (k : Fin (m^2)) (t : ℝ) : G k t = if t / D.τ ∈ bin J (m^2) k then
      lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, 1, rowop f a]
        ![t, D.τ * pt J m 1 b k, 0, D.τ * pt J m 2 b' k] else 0 := by
    simp only [G]
    split
    · rw [one_smul]
    · exact lord_zero _ (i := 0) (zero_smul _ _) _
  have ig (k : Fin (m^2)) : Integrable (G k) (leb (D.τ*J)) := by
    rw [show G k = fun t => _ from funext (gi k)]
    refine Integrable.indicator (s := {t : ℝ | t / D.τ ∈ bin J (m^2) k}) (f := fun t => lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, 1, rowop f a]
        ![t, D.τ * pt J m 1 b k, 0, D.τ * pt J m 2 b' k]) ?_ ((measurable_id.div_const _) (bin_meas _ _ _))
    refine lord_integrable hY (β := D.τ*J) (fun j => MB.const _) (fun j => ?_) (fun j => ?_)
    · fin_cases j
      · exact measurable_id
      · exact measurable_const
      · exact measurable_const
      · exact measurable_const
    · have hb (c b) : |D.τ * pt J m c b k| ≤ D.τ * J := by
        have := pt_mem hJ m c b k
        rw [abs_of_nonneg (mul_nonneg hD.τpos.le this.1)]
        exact mul_le_mul_of_nonneg_left this.2 hD.τpos.le
      fin_cases j
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change |t| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb 1 b
      · exact ae_of_all _ fun _ => by simpa using mul_nonneg hD.τpos.le hJ.le
      · exact ae_of_all _ fun _ => hb 2 b'
  simp only [one]
  rw [← integral_finset_sum _ fun k _ => ig k]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hx : t / D.τ ∈ Set.Ioc (0:ℝ) J := ⟨div_pos ht.1 hD.τpos, by rw [div_le_iff₀ hD.τpos]; linarith [ht.2]⟩
  have hl := ix_lt hJ (pow_pos hm 2) hx
  rw [Finset.sum_eq_single (⟨ix J (m^2) (t/D.τ), hl⟩ : Fin (m^2))]
  · rw [gi, if_pos ⟨hx, rfl⟩]; rfl
  · intro k _ hk
    rw [gi, if_neg fun h => hk (Fin.ext h.2.symm)]
  · simp
theorem slip (β : ℝ) {F : ℝ × ℝ → ℂ} (hF : Integrable F ((leb β).prod (leb β))) :
    ∫ r : R4, F (r.1, r.2.2.1) ∂(leb β).prod ((Measure.dirac 0).prod ((leb β).prod (Measure.dirac 0))) =
      ∫ p, F p ∂(leb β).prod (leb β) := by
  have h1 : Measurable fun q : ℝ × ℝ × ℝ => q.2.1 := measurable_fst.comp measurable_snd
  have e1 : ((Measure.dirac (0:ℝ)).prod ((leb β).prod (Measure.dirac (0:ℝ)))).map (fun q : ℝ × ℝ × ℝ => q.2.1) = leb β := by
    rw [show (fun q : ℝ × ℝ × ℝ => q.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have e2 : ((leb β).prod ((Measure.dirac (0:ℝ)).prod ((leb β).prod (Measure.dirac (0:ℝ))))).map
      (Prod.map id fun q : ℝ × ℝ × ℝ => q.2.1) = (leb β).prod (leb β) := by
    rw [← Measure.map_prod_map _ _ measurable_id h1, Measure.map_id, e1]
  rw [← e2] at hF ⊢
  exact (integral_map (measurable_id.prodMap h1).aemeasurable hF.aestronglyMeasurable).symm

/-- sum over the pairs of bins of the fourth order contraction -/
theorem sum4 (hD : D.Good) (m : ℕ) (hm : 0 < m) (b b' : Bool) (f g : HI.Site d → ℝ) (a a' : ℝ) (i j : E) :
    ∑ k : Fin (m^2), ∑ l : Fin (m^2), con (p4 f g i j k l) ![0,-(a:ℂ),0,-(a':ℂ)]
        (zb D ε μ d J Op (bin J (m^2)) (u4 J m b b' k l)) =
      ∫ p : ℝ × ℝ, lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, Op j, rowop g a']
        (t4 D.τ J m b b' p.1 p.2) ∂(leb (D.τ*J)).prod (leb (D.τ*J)) := by
  have hJ : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hY := two_herm (Hmu_herm D d ε μ)
  have hu (k l : ℕ) (r) : 0 ≤ u4 J m b b' k l r ∧ u4 J m b b' k l r ≤ J := by
    unfold u4; split <;> exact pt_mem hJ _ _ _ _
  have hok (k l : Fin (m^2)) := model_cut_ok (ε := ε) (μ := μ) (d := d) Op hD (I := bin J (m^2)) (bin_meas _ _) (hu k l)
  let G (k l : Fin (m^2)) (p : ℝ × ℝ) : ℂ := lord (D.τ*J) (two (Hmu D d ε μ))
    ![(if p.1 / D.τ ∈ bin J (m^2) k then (1:ℂ) else 0) • Op i, rowop f a,
      (if p.2 / D.τ ∈ bin J (m^2) l then (1:ℂ) else 0) • Op j, rowop g a']
    ![p.1, D.τ * pt J m 1 b k, p.2, D.τ * pt J m 1 b' l]
  have gi (k l : Fin (m^2)) (p : ℝ × ℝ) : G k l p = if p.1 / D.τ ∈ bin J (m^2) k ∧ p.2 / D.τ ∈ bin J (m^2) l then
      lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, Op j, rowop g a']
        ![p.1, D.τ * pt J m 1 b k, p.2, D.τ * pt J m 1 b' l] else 0 := by
    simp only [G]
    by_cases h1 : p.1 / D.τ ∈ bin J (m^2) k
    · by_cases h2 : p.2 / D.τ ∈ bin J (m^2) l
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1,h2⟩, one_smul, one_smul]
      · have h3 : ¬(p.1 / D.τ ∈ bin J (m^2) k ∧ p.2 / D.τ ∈ bin J (m^2) l) := fun h => h2 h.2
        rw [if_neg h3, if_neg h2]
        exact lord_zero _ (i := 2) (zero_smul _ _) _
    · have h3 : ¬(p.1 / D.τ ∈ bin J (m^2) k ∧ p.2 / D.τ ∈ bin J (m^2) l) := fun h => h1 h.1
      rw [if_neg h3, if_neg h1]
      exact lord_zero _ (i := 0) (zero_smul _ _) _
  have mem : ∀ᵐ t ∂leb (D.τ*J), t ∈ Set.Ioc 0 (D.τ*J) := ae_restrict_mem measurableSet_Ioc
  have m1 : ∀ᵐ p ∂(leb (D.τ*J)).prod (leb (D.τ*J)), p.1 ∈ Set.Ioc 0 (D.τ*J) := Measure.quasiMeasurePreserving_fst.ae mem
  have m2 : ∀ᵐ p ∂(leb (D.τ*J)).prod (leb (D.τ*J)), p.2 ∈ Set.Ioc 0 (D.τ*J) := Measure.quasiMeasurePreserving_snd.ae mem
  have ig (k l : Fin (m^2)) : Integrable (G k l) ((leb (D.τ*J)).prod (leb (D.τ*J))) := by
    rw [show G k l = fun p => _ from funext (gi k l)]
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 / D.τ ∈ bin J (m^2) k ∧ p.2 / D.τ ∈ bin J (m^2) l} :=
      ((measurable_fst.div_const _) (bin_meas _ _ _)).inter ((measurable_snd.div_const _) (bin_meas _ _ _))
    suffices h : Integrable (fun p : ℝ × ℝ => lord (D.τ*J) (two (Hmu D d ε μ)) ![Op i, rowop f a, Op j, rowop g a']
        ![p.1, D.τ * pt J m 1 b k, p.2, D.τ * pt J m 1 b' l]) ((leb (D.τ*J)).prod (leb (D.τ*J))) by
      refine (h.indicator hs).congr (ae_of_all _ fun p => ?_)
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    refine lord_integrable hY (β := D.τ*J) (fun j => MB.const _) (fun j => ?_) (fun j => ?_)
    · fin_cases j
      · exact measurable_fst
      · exact measurable_const
      · exact measurable_snd
      · exact measurable_const
    · have hb (k : Fin (m^2)) (b) : |D.τ * pt J m 1 b k| ≤ D.τ * J := by
        have := pt_mem hJ m 1 b k
        rw [abs_of_nonneg (mul_nonneg hD.τpos.le this.1)]
        exact mul_le_mul_of_nonneg_left this.2 hD.τpos.le
      fin_cases j
      · filter_upwards [m1] with p ht
        change |p.1| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb k b
      · filter_upwards [m2] with p ht
        change |p.2| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb l b'
  have one (k l : Fin (m^2)) : con (p4 f g i j k l) ![0,-(a:ℂ),0,-(a':ℂ)]
      (zb D ε μ d J Op (bin J (m^2)) (u4 J m b b' k l)) = ∫ p, G k l p ∂(leb (D.τ*J)).prod (leb (D.τ*J)) := by
    unfold zb
    rw [con_zex (hok k l) ![.ev, .at false, .ev, .at true] _ _ (by
      intro q
      fin_cases q
      · exact fit_ev k i
      · exact fit_at false f _
      · exact fit_ev l j
      · exact fit_at true g _), ← slip _ (ig k l)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change lord (D.τ*J) (two (Hmu D d ε μ)) _ _ = lord (D.τ*J) (two (Hmu D d ε μ)) _ _
    congr 1
    · funext q
      fin_cases q
      · exact ev_op Op _ k i _ _
      · exact at_op Op _ false f a _
      · exact ev_op Op _ l j _ _
      · exact at_op Op _ true g a' _
    · funext q
      fin_cases q <;> rfl
  simp only [one]
  simp only [← integral_finset_sum _ fun l (_ : l ∈ (Finset.univ : Finset (Fin (m^2)))) => ig _ l]
  rw [← integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => ig k l]
  refine integral_congr_ae ?_
  filter_upwards [m1, m2] with p h1 h2
  have hx (t : ℝ) (ht : t ∈ Set.Ioc 0 (D.τ*J)) : t / D.τ ∈ Set.Ioc (0:ℝ) J :=
    ⟨div_pos ht.1 hD.τpos, by rw [div_le_iff₀ hD.τpos]; linarith [ht.2]⟩
  have l1 := ix_lt hJ (pow_pos hm 2) (hx _ h1)
  have l2 := ix_lt hJ (pow_pos hm 2) (hx _ h2)
  rw [Finset.sum_eq_single (⟨ix J (m^2) (p.1/D.τ), l1⟩ : Fin (m^2)),
    Finset.sum_eq_single (⟨ix J (m^2) (p.2/D.τ), l2⟩ : Fin (m^2))]
  · rw [gi, if_pos ⟨⟨hx _ h1, rfl⟩, hx _ h2, rfl⟩]; rfl
  · intro k _ hk
    rw [gi, if_neg fun h => hk (Fin.ext h.2.2.symm)]
  · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by rw [gi, if_neg fun h => hk (Fin.ext h.1.2.symm)]
  · simp

/-- **Exact side of (H19)**: binned contractions of `zex` tend to the third trace. -/
theorem exact3 (hD : D.Good) (f : HI.Site d → ℝ) (a : ℝ) (i : E) :
    Tendsto (fun m : ℕ => avB fun b b' => ∑ k : Fin (m^2), con (p3 f i k) ![0,-(a:ℂ),1,-(a:ℂ)]
      (zb D ε μ d J Op (bin J (m^2)) (u3 J m b b' k))) atTop
      (𝓝 ((D.τ*J : ℝ) * (gexp (D.τ*J) (two (Hmu D d ε μ)) * V84.tri (rowop f a) (Op i)).trace)) := by
  have hJ : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hY := two_herm (Hmu_herm D d ε μ)
  refine (three_lim hY hD.τpos hJ (rowop f a) (Op i)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold avB
  simp only [sum3 Op hD m hm]
  rw [integral_div]
  congr 1
  have ii (b b' : Bool) : Integrable (fun t => lord (D.τ*J) (two (Hmu D d ε μ))
      ![Op i, rowop f a, 1, rowop f a] (t3 D.τ J m b b' t)) (leb (D.τ*J)) := by
    refine lord_integrable hY (β := D.τ*J) (fun j => MB.const _) (fun j => ?_) (fun j => ?_)
    · fin_cases j
      · exact measurable_id
      · exact pt_meas J m 1 b D.τ
      · exact measurable_const
      · exact pt_meas J m 2 b' D.τ
    · have hb (c b) (t : ℝ) : |D.τ * pt J m c b (ix J (m^2) (t/D.τ))| ≤ D.τ * J := by
        have := pt_mem hJ m c b (ix J (m^2) (t/D.τ))
        rw [abs_of_nonneg (mul_nonneg hD.τpos.le this.1)]
        exact mul_le_mul_of_nonneg_left this.2 hD.τpos.le
      fin_cases j
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change |t| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb 1 b _
      · exact ae_of_all _ fun _ => by change |(0:ℝ)| ≤ _; simpa using mul_nonneg hD.τpos.le hJ.le
      · exact ae_of_all _ fun _ => hb 2 b' _
  rw [integral_finset_sum _ fun b _ => integrable_finset_sum _ fun b' _ => ii b b']
  exact Finset.sum_congr rfl fun b _ => integral_finset_sum _ fun b' _ => ii b b'

/-- **Exact side of (H22)** for one pair of bonds. -/
theorem exact4 (hD : D.Good) (f g : HI.Site d → ℝ) (a a' : ℝ) (i j : E) :
    Tendsto (fun m : ℕ => avB fun b b' => ∑ k : Fin (m^2), ∑ l : Fin (m^2),
      con (p4 f g i j k l) ![0,-(a:ℂ),0,-(a':ℂ)] (zb D ε μ d J Op (bin J (m^2)) (u4 J m b b' k l))) atTop
      (𝓝 ((D.τ*J : ℝ) * ∫ u in (0:ℝ)..(D.τ*J), corr (D.τ*J) (two (Hmu D d ε μ))
        (sym (rowop f a) (Op i)) (sym (rowop g a') (Op j)) u)) := by
  have hJ : (0:ℝ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hY := two_herm (Hmu_herm D d ε μ)
  refine (four_lim hY hD.τpos hJ (rowop f a) (Op i) (rowop g a') (Op j)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold avB
  simp only [sum4 Op hD m hm]
  rw [integral_div]
  congr 1
  have mem : ∀ᵐ t ∂leb (D.τ*J), t ∈ Set.Ioc 0 (D.τ*J) := ae_restrict_mem measurableSet_Ioc
  have ii (b b' : Bool) : Integrable (fun p : ℝ × ℝ => lord (D.τ*J) (two (Hmu D d ε μ))
      ![Op i, rowop f a, Op j, rowop g a'] (t4 D.τ J m b b' p.1 p.2)) ((leb (D.τ*J)).prod (leb (D.τ*J))) := by
    refine lord_integrable hY (β := D.τ*J) (fun j => MB.const _) (fun j => ?_) (fun j => ?_)
    · fin_cases j
      · exact measurable_fst
      · exact (pt_meas J m 1 b D.τ).comp measurable_fst
      · exact measurable_snd
      · exact (pt_meas J m 1 b' D.τ).comp measurable_snd
    · have hb (b) (t : ℝ) : |D.τ * pt J m 1 b (ix J (m^2) (t/D.τ))| ≤ D.τ * J := by
        have := pt_mem hJ m 1 b (ix J (m^2) (t/D.τ))
        rw [abs_of_nonneg (mul_nonneg hD.τpos.le this.1)]
        exact mul_le_mul_of_nonneg_left this.2 hD.τpos.le
      fin_cases j
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae mem] with p ht
        change |p.1| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb b _
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae mem] with p ht
        change |p.2| ≤ _; rw [abs_of_pos ht.1]; exact ht.2
      · exact ae_of_all _ fun _ => hb b' _
  rw [integral_finset_sum _ fun b _ => integrable_finset_sum _ fun b' _ => ii b b']
  exact Finset.sum_congr rfl fun b _ => integral_finset_sum _ fun b' _ => ii b b'
end FH.V84S
#print axioms FH.V84S.three_lim
#print axioms FH.V84S.four_lim
#print axioms FH.V84S.sum3
#print axioms FH.V84S.sum4
#print axioms FH.V84S.exact3
#print axioms FH.V84S.exact4
