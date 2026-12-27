/-
V84K_Field. `Q84.Field` from almost-sure inputs only.

`Request.meas` (measurability at every history) and `Tame` (a bound at every
history) are not available when lcb gives `RQ.EarlierT`: pathwise statements
then hold at the retained histories only. Here
* `RequestT` is `Q84.Need.Request` without `meas`; the measurability of the
  density of the law follows from the integrability of the vacant coefficient
  (`exp_ae`);
* `TameT` asks a bound and measurability only for a version that agrees with
  the potential at the retained histories.
`field_close` is `V84S.field_close` with these. The proofs of con_law to
field_of are those of V84Z_Law, V84Z_Density, V84S_Disc, V84S_Square and
V84S_Field with the hypothesis `meas` removed.
INPUT HYPOTHESES: RequestT, TameT, V84S.Kernels.
-/
import FH.V84K_Clauses
import FH.RQ_Need

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84KF
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84S FH.V84J

/-- `Q84.Need.Request` without `meas`. INPUT. -/
structure RequestT {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {T E : Type} [Fintype T] [Fintype E] (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (N : ℕ) (η : ℝ) : Prop where
  small : η ≤ (Nn d ^ 40)⁻¹
  sharp : ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O))
  int : ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    EffInt b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ I) (cutV b ε hor d τ I) N
  intw : ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N
  three : Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N η
  four : Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N η

section Z
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {T E : Type} [Fintype T] [Fintype E] {c : Cst} {R₀ : ℝ} {N : ℕ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ}
  {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the weight of the law is a.e. measurable as soon as one probed integrand is integrable -/
theorem exp_ae (hD : D.Good) (h₂ : 2 ≤ d) (hi : EffInt b ε P hor d J c R₀ r ρ τ N) :
    AEMeasurable (fun γ : HB d J => Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re) (muB P J 0 ∅) := by
  have hc (A : Jet (Coord T (Pl d) E)) : con 0 1 A = Jet.zeroProbe A := by
    rw [con_eq, Finset.sum_eq_single (Slot.vacant : Slot (Coord T (Pl d) E))]
    · simp [coef, Slot.vacant, Jet.zeroProbe]
    · intro v _ hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hq]; rfl), zero_mul]
    · simp
  have h := (con_int _ hi 0 1).2.re.aestronglyMeasurable.aemeasurable
  refine h.congr (ae_of_all _ fun γ => ?_)
  change (con 0 1 (expJ _)).re = _
  rw [hc, zero_exp, zero_WJ]
  have e : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ = (((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re : ℂ) :=
    Complex.ext rfl (scal_real b ε P hor d J c R₀ hD h₂ N γ)
  change _ = Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re
  generalize (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ = w at e ⊢
  rw [e, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re]
end Z

section A
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E] (c : Cst) (R₀ : ℝ)
  (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
/-- The same against the positive law of (H10), normalized by Z_per. -/
theorem con_law (hD : D.Good) (h₂ : 2 ≤ d) (N : ℕ) (h : EffInt b ε P hor d J c R₀ r ρ τ N)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (o : Fin 4 → ℂ) :
    con p o (effJ b ε P hor d J c R₀ r ρ τ N) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))) ∂law b ε P hor d J c R₀ N ∧
    Integrable (fun γ => HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))))
      (law b ε P hor d J c R₀ N) := by
  set Z := Zeff b ε P hor d J c R₀ N
  let w : HB d J → ℝ := fun γ => Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Z
  have wm : AEMeasurable w (muB P J 0 ∅) := (exp_ae hD h₂ h).div_const _
  have w0 : ∀ γ, 0 ≤ w γ := fun γ => by positivity
  let F : HB d J → ℂ := fun γ => HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ)))
  have e (γ) : (w γ : ℂ) * F γ = con p o (expJ (WJ b ε P hor d J c R₀ r ρ τ N γ)) / (Z : ℂ) := by
    rw [con_exp, zero_WJ]
    have hr : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ =
        (((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re : ℂ) :=
      Complex.ext rfl (scal_real b ε P hor d J c R₀ hD h₂ N γ)
    conv_rhs => rw [hr]
    simp only [w, F]
    push_cast
    ring
  have hi := (con_int _ h p o).2.div_const (Z : ℂ)
  have hl : law b ε P hor d J c R₀ N = (muB P J 0 ∅).withDensity fun γ : HB d J => ((w γ).toNNReal : ENNReal) := rfl
  have wn : AEMeasurable (fun γ : HB d J => (w γ).toNNReal) (muB P J 0 ∅) := wm.real_toNNReal
  have cast (γ) : ((w γ).toNNReal : ℝ) = w γ := Real.coe_toNNReal _ (w0 γ)
  constructor
  · rw [effJ_exp, (con_int _ h p o).1, hl, integral_withDensity_eq_integral_smul₀ wn,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    change _ = ((w γ).toNNReal : ℝ) • F γ
    rw [cast, Complex.real_smul]
    exact (e γ).symm
  · rw [hl, integrable_withDensity_iff_integrable_smul₀ wn]
    refine hi.congr (ae_of_all _ fun γ => ?_)
    change _ = ((w γ).toNNReal : ℝ) • F γ
    rw [cast, Complex.real_smul]
    exact (e γ).symm

end A
section B
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

variable {b ε P hor d J c R₀ ρ τ} {μ : ℝ} {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J}
  {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}
/-- **Density moment of the law against the Gibbs state.** The offset a may
have size N^5; K bounds the row and the offset. -/
theorem density (hD : D.Good) (h₂ : 2 ≤ d) (hZ : (model D ε μ d J u O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O)))
    (hi : EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N)
    (t : T) {f : HI.Site d → ℝ} {a K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (ha : |a| ≤ K) :
    let p : Fin 4 → Coord T (Pl d) E → ℂ := ![0, row f t, 0, row f t]
    let Φ := fun γ : HB d J => (potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅
    let R := fun γ : HB d J => ∑ x, (f x : ℂ) * ((vl γ.1 (vP d x) (u t)).n : ℝ)
    ‖(∫ γ, (R γ + blk p (Φ γ) {1} - a) * (R γ + blk p (Φ γ) {3} - a) + blk p (Φ γ) {1,3}
        ∂law b ε P hor d J c R₀ N) -
      ((pf (D.τ * J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N : ℝ) : ℂ) *
        HI.gib (D.τ * J) (two (Hmu D d ε μ)) (rowop f a * rowop f a)‖ ≤ K^2 * η := by
  intro p Φ R
  have hs : Shape p := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have law := (con_law b ε P hor d J c R₀ (Readout.sample u hu) ρ τ hD h₂ N hi h7.1 p
    ![1, -(a:ℂ), 1, -(a:ℂ)]).1
  have e (γ : HB d J) : HY.p15 (off ![1, -(a:ℂ), 1, -(a:ℂ)]
      (blk p (WJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N γ))) =
      (R γ + blk p (Φ γ) {1} - a) * (R γ + blk p (Φ γ) {3} - a) + blk p (Φ γ) {1,3} := by
    have h := second_terms hs (dens d J (Readout.sample u hu) γ) (slope d J ρ γ) (Φ γ) rfl rfl
      (-(a:ℂ)) (-(a:ℂ))
    have r1 : rd (p 1) (dens d J (Readout.sample u hu) γ) = R γ := rd_row f t _
    have r3 : rd (p 3) (dens d J (Readout.sample u hu) γ) = R γ := rd_row f t _
    rw [r1, r3] at h
    simpa only [sub_eq_add_neg] using h
  simp only [e] at law
  have hz : (Zeff b ε P hor d J c R₀ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h7.1.ne'
  have hpf : (pf (D.τ * J) (two (Hmu D d ε μ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pf_pos (two_herm (Hmu_herm D d ε μ)) _).ne'
  have g : ((pf (D.τ * J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N : ℝ) : ℂ) *
      HI.gib (D.τ * J) (two (Hmu D d ε μ)) (rowop f a * rowop f a) =
      con p ![1, -(a:ℂ), 1, -(a:ℂ)] (zex (model D ε μ d J u O)) / (Zeff b ε P hor d J c R₀ N : ℂ) := by
    rw [con_density hZ]
    unfold HI.gib
    push_cast
    field_simp
  rw [← law, g, ← sub_div, ← con_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h7.1,
    div_le_iff₀ h7.1, con_sub, norm_sub_rev, ← con_sub]
  have hb := con_bound p ![1, -(a:ℂ), 1, -(a:ℂ)] (M := ![1,K,1,K]) (by
      have hrow : ∀ q, ‖row (E := E) f t q‖ ≤ K := by
        rintro (⟨t',y⟩ | e)
        · change ‖if t' = t then (f ((vP d).symm y) : ℂ) else 0‖ ≤ K
          split
          · rw [Complex.norm_real]; exact hf _
          · simp; linarith
        · simp [V84Z.row]; linarith
      intro i q
      fin_cases i
      · simp [p]
      · exact hrow q
      · simp [p]
      · exact hrow q) (by
      intro i
      fin_cases i
      · simp
      · simpa using ha
      · simp
      · simpa using ha)
    (zex (model D ε μ d J u O) - effJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N)
  refine hb.trans ?_
  have : ∏ i, (![1,K,1,K] : Fin 4 → ℝ) i = K^2 := by simp [Fin.prod_univ_four]; ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left h7.2.2 (by positivity)

/-- **Density moment with the Gibbs normalization**, in the form used by
`J86S.DensityMoment.moment` (both signs). With K = Nn^5 and η ≤ Nn^-40 the
error is of order Nn^-28. -/
theorem density_gibbs (hD : D.Good) (h₂ : 2 ≤ d) (hZ : (model D ε μ d J u O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O)))
    (hi : EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N)
    (t : T) {f : HI.Site d → ℝ} {a K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (ha : |a| ≤ K) :
    let p : Fin 4 → Coord T (Pl d) E → ℂ := ![0, row f t, 0, row f t]
    let Φ := fun γ : HB d J => (potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅
    let R := fun γ : HB d J => ∑ x, (f x : ℂ) * ((vl γ.1 (vP d x) (u t)).n : ℝ)
    ‖(∫ γ, (R γ + blk p (Φ γ) {1} - a) * (R γ + blk p (Φ γ) {3} - a) + blk p (Φ γ) {1,3}
        ∂law b ε P hor d J c R₀ N) -
      HI.gib (D.τ * J) (two (Hmu D d ε μ)) (rowop f a * rowop f a)‖ ≤
        (K^2 + (K * (6 * Nn d + 1))^2) * η := by
  intro p Φ R
  have h1 := density hD h₂ hZ h7 hi t hK hf ha
  have h2 := ratio hZ h7 (zero_effJ hD h₂ hi)
  set g := HI.gib (D.τ * J) (two (Hmu D d ε μ)) (rowop f a * rowop f a)
  set q := pf (D.τ * J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N
  have hg : ‖g‖ ≤ (K * (6 * Nn d + 1))^2 := by
    have hs := rowop_size hK hf ha
    simp only [g]
    rw [gib_rG, _root_.sq]
    exact (Pm.ex_le (rG_state (two_herm (Hmu_herm D d ε μ)) _) _).trans ((FH.HR.opN_mul _ _).trans
      (mul_le_mul hs hs (opN_nonneg _) ((opN_nonneg _).trans hs)))
  have h3 : ‖(q : ℂ) * g - g‖ ≤ η * (K * (6 * Nn d + 1))^2 := by
    rw [← sub_one_mul, norm_mul]
    refine mul_le_mul ?_ hg (norm_nonneg _) ((abs_nonneg _).trans h2)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((q : ℂ) * g) _).trans (by
    have := add_le_add h1 h3
    linarith)
end B
section C
variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}
/-- the residual of all bins of one bond, order three -/
theorem res3 (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) (m : ℕ) (s s' : Bool)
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
theorem res4 (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) (m : ℕ) (s s' : Bool)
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

theorem RequestT.Zpos (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η) :
    0 < Zeff b ε P hor d J c R₀ N := (h.sharp (fun _ => 0) (fun _ => ⟨le_rfl, (Jpos J).le⟩)).1

/-- **(H19), effective side against the exact third derivative.** The error
does not see the number of bins. -/
theorem close3 (hD : D.Good) (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) {l : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) {γ : ℝ} (hγ : 0 < γ) (r₀ : ℝ) :
    ∀ᶠ m : ℕ in atTop, |(disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re -
      pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N *
        V84.third D ⟨r₀, ε, d, D.τ*J, μ⟩ f o| ≤ 2 * Nn d * (K^2 * η) + γ := by
  have hZ := RequestT.Zpos h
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

/-- **(H22), effective side against β chi_F.** -/
theorem close4 (hD : D.Good) (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) {a : Link d → E} (ha : ∀ e, Op (a e) = Je D.bF e) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, |(disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m).re -
      pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N *
        ((D.τ*J) * chiF (D.τ*J) (two (Hmu D d ε μ)) (HI.FW D (Wfld f o)))| ≤ (2 * Nn d)^2 * (K^2 * η) + γ := by
  have hZ := RequestT.Zpos h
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
open FH.V84R (nm Sub Slopes Ph esg)
theorem split4 (hD : D.Good) (h₂ : 2 ≤ d) (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {z : E → ℂ} (ho : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hv : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {a : Link d → E} (ha : ∀ e, z (a e) = -1) (m : ℕ)
    (hI : ∀ s s' e e' k l n, Integrable (V84S.I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n) (law b ε P hor d J c R₀ N)) :
    (∀ γ : HB d J, (V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ).re = 0) ∧
    (disc4 b ε P hor (J := J) c R₀ ρ τ N f o a m).re =
      (∫ γ, (V84S.S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ).re ∂law b ε P hor d J c R₀ N) +
        ∑ n, V84S.T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n := by
  have hZ := RequestT.Zpos h
  let X (s : Bool) (e : Link d) (k : Fin (m^2)) (γ : HB d J) := V84S.X4 b ε P hor c R₀ ρ τ N (f e) (o e) (a e) m s k γ
  constructor
  · intro γ
    unfold V84S.S4
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re, Complex.re_sum,
      Finset.sum_eq_zero fun s _ => ?_, zero_div]
    rw [Complex.re_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_eq_zero fun k _ => X4_im hD ho hv (f e) (o e) (ha e) m s k γ
  have one (s s' e e' k l) : Integrable (fun γ => X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) ∧
      con (p4 (f e) (f e') (a e) (a e') k l) ![0,-(o e:ℂ),0,-(o e':ℂ)]
        (eb b ε P hor d J c R₀ ρ τ N m (u4 J m s s' k l) (u4_mem J m s s' k l)) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, X s e k γ * X s' e' l γ ∂law b ε P hor d J c R₀ N +
        ∑ n, ∫ γ, V84S.I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ ∂law b ε P hor d J c R₀ N := by
    have hp : Shape (p4 (d := d) (f e) (f e') (a e) (a e') k l) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hi := h.int (m^2) _ (bins (J := J) (m^2)) _ (u4_mem J m s s' k l)
    obtain ⟨h1, h2⟩ := con_law b ε P hor d J c R₀ _ _ _ hD h₂ N hi hZ (p4 (d := d) (f e) (f e') (a e) (a e') k l)
      ![0,-(o e:ℂ),0,-(o e':ℂ)]
    have q (γ : HB d J) : HY.p15 (off ![0,-(o e:ℂ),0,-(o e':ℂ)] (blk (p4 (d := d) (f e) (f e') (a e) (a e') k l)
        (WJ b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
          (cutV b ε hor d τ (bin J (m^2))) N γ))) =
        X s e k γ * X s' e' l γ + ∑ n, V84S.I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ := by
      refine (fourth_terms hp _ _ _ _ _).trans ?_
      have := pair_read (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (ρ := ρ) (τ := τ) (N := N)
        (f e) (f e') (o e) (o e') (a e) (a e') m s s' k l γ
      exact congrArg₂ (· + ·) (congrArg₂ (· * ·) this.1 this.2) rfl
    simp only [q] at h1 h2
    have hs : Integrable (fun γ => ∑ n, V84S.I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ) (law b ε P hor d J c R₀ N) :=
      integrable_finset_sum _ fun n _ => hI s s' e e' k l n
    have hq : Integrable (fun γ => X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) :=
      (h2.sub hs).congr (ae_of_all _ fun γ => add_sub_cancel_right _ _)
    refine ⟨hq, ?_⟩
    rw [integral_add hq hs, integral_finset_sum _ fun n _ => hI s s' e e' k l n] at h1
    exact h1
  have sq (γ : HB d J) : V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ * V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ =
      avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ := by
    have hh (s s') : ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ = (∑ e, ∑ k, X s e k γ) * ∑ e, ∑ k, X s' e k γ := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_mul_sum]
    unfold avB S4
    simp only [hh, Fintype.sum_bool]
    ring
  have iA (s s') : Integrable (fun γ => ∑ e, ∑ e', ∑ k, ∑ l, X s e k γ * X s' e' l γ) (law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1
  have iS : Integrable (fun γ => V84S.S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ) (law b ε P hor d J c R₀ N) := by
    simp only [sq]
    exact (integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => iA s s').div_const 4
  have eS : ∫ γ, V84S.S4 b ε P hor (J := J) c R₀ ρ τ N f o a m γ * V84S.S4 b ε P hor c R₀ ρ τ N f o a m γ ∂law b ε P hor d J c R₀ N =
      avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, ∫ γ, X s e k γ * X s' e' l γ ∂law b ε P hor d J c R₀ N := by
    simp only [sq]
    unfold avB
    rw [integral_div, integral_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => iA s s']
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finset_sum _ fun s' _ => iA s s']
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => (one s s' e e' k l).1]
    exact Finset.sum_congr rfl fun k _ => integral_finset_sum _ fun l _ => (one s s' e e' k l).1
  have re1 := reCLM_int iS
  rw [re1, eS]
  unfold V84S.T4 disc4
  rw [← Complex.re_sum, ← avB_sum, ← Complex.add_re]
  congr 1
  unfold avB
  rw [← add_div]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11))), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => (one s s' e e' k l).2
variable (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d)
/-- **`J86S.DensityMoment` on the path**, from `Request`. -/
def densityMoment (hD : D.Good) (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    (hB : ∀ (k : Fin J) s x, 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K)
    (ho : ∀ e, |o e| ≤ K) (r₀ : ℝ) {C : ℝ} (hC : 2 * dErr d K η ≤ C)
    (t : Link d × Fin J → ℝ) (ht : ∀ z, 0 ≤ t z ∧ t z ≤ 1) :
    J86S.DensityMoment (FH.C86Q.path b ε P hor d J c R₀ N q h₂) f o
      (J86S.exactMoment D ⟨r₀, ε, d, D.τ*J, μ⟩ f o) C := by
  have key (z : Link d × Fin J) :
      let Q := FH.C86Q.path b ε P hor d J c R₀ N q h₂
      Integrable (fun γ => ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) + vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z) γ) Q.ℙ ∧
      ‖(∫ γ, ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) + vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z) γ ∂Q.ℙ) -
        HI.gib (D.τ * J) (two (Hmu D d ε μ)) (Wfld f o z.1 * Wfld f o z.1)‖ ≤ dErr d K η := by
    intro Q
    have hu := uv_mem (J := J) z.2.isLt (ht z)
    have hZ : (model D ε μ d J (uv z.2 (t z)) (fun _ => Op)).Ok :=
      model_ok hD hu fun e i j => ⟨measurable_const, _, fun _ => le_rfl⟩
    have h7 := h.sharp _ hu
    have g := density_gibbs hD h₂ hZ h7 (h.intw _ hu) false hK (hf z.1) (ho z.1)
    rw [rowop_field] at g
    let p : Fin 4 → Coord Bool (Pl d) E → ℂ := ![0, V84Z.row (f z.1) false, 0, V84Z.row (f z.1) false]
    have hp : Shape p := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have i2 := (con_law b ε P hor d J c R₀ _ _ _ hD h₂ N (h.intw _ hu) h7.1 p ![1,-(o z.1:ℂ),1,-(o z.1:ℂ)]).2
    have B1 (γ : HB d J) := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
      z.2.isLt (ht z) hu false rfl (f z.1) 1 p rfl γ
    have B3 (γ : HB d J) := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
      z.2.isLt (ht z) hu false rfl (f z.1) 3 p rfl γ
    have sqr (γ : HB d J) : ((HR.Rt Q f o z.1 z.2 (t z) γ ^ 2 : ℝ) : ℂ) =
        (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) : ℝ) : ℂ) - o z.1) *
        (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) : ℝ) : ℂ) - o z.1) := by
      change (((∑ x, f z.1 x * (FH.C86.core b ε P hor d J c R₀ N h₂ z.2 γ).1 x (t z) - o z.1)^2 : ℝ) : ℂ) = _
      push_cast; ring
    constructor
    · refine i2.congr (ae_of_all _ fun γ => ?_)
      have e := second_terms hp (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) (V84Z.slope d J ρ γ)
        ((potN b ε P hor d J c R₀ (Readout.sample (uv z.2 (t z)) hu) ρ τ N).on Finset.univ γ ∅) rfl rfl
        (-(o z.1:ℂ)) (-(o z.1:ℂ))
      rw [B1, B3] at e
      refine e.trans ?_
      beta_reduce
      rw [sqr]; rfl
    · refine le_trans (le_of_eq ?_) g
      congr 2
      refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      beta_reduce
      rw [sqr, ← B1 γ]
      have r1 : rd (p 1) (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) =
        ∑ x, (f z.1 x : ℂ) * ((vl γ.1 (vP d x) (uv z.2 (t z) false)).n : ℝ) := rd_row _ _ _
      have b3 := (B1 γ).trans (B3 γ).symm
      have r3 : rd (p 3) (dens d J (Readout.sample (uv z.2 (t z)) hu) γ) =
        ∑ x, (f z.1 x : ℂ) * ((vl γ.1 (vP d x) (uv z.2 (t z) false)).n : ℝ) := rd_row _ _ _
      refine congrArg₂ (· + ·) (congrArg₂ (· * ·) ?_ ?_) rfl
      · rw [r1]
      · rw [b3, r3]
  refine {
    t := t
    ht := ht
    vv := fun z => vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (t z) (ht z)
    e := fun _ => dErr d K η
    residual := ?_
    meas := fun z => ?_
    int := fun z => ?_
    moment := fun z => ?_ }
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (J86S.Index (FH.C86Q.path b ε P hor d J c R₀ N q h₂)) : ℝ) = 2 * Nn d * J := by
      change (Fintype.card (Link d × Fin J) : ℝ) = _
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [V84.cardL]
    rw [this]
    have hn : 0 ≤ Nn d * (J:ℝ) := by unfold Nn; positivity
    calc 2 * Nn d * J * dErr d K η = 2 * dErr d K η * (Nn d * J) := by ring
      _ ≤ C * (Nn d * J) := mul_le_mul_of_nonneg_right hC hn
  · refine AEStronglyMeasurable.pow (AEStronglyMeasurable.sub ?_ aestronglyMeasurable_const) 2
    exact Finset.aestronglyMeasurable_fun_sum _ fun x _ => (hB z.2 (t z) x (ht z).1 (ht z).2).const_mul _
  · refine (key z).1.re.congr (ae_of_all _ fun γ => ?_)
    exact (Complex.add_re _ _).trans (congrArg (· + _) (Complex.ofReal_re _))
  · have k2 := (Complex.abs_re_le_norm _).trans (key z).2
    rw [Complex.sub_re, ← reCLM_int (key z).1] at k2
    simp only [Complex.add_re, Complex.ofReal_re] at k2
    exact (abs_le.mp k2).2

/-! ## the field -/

/-- **`Q84.Field` on the path.** CONDITIONAL on `Request` (open, group A of H.13 (modules W13_*, W13L_*)) and
`Match` (open), and on measurability hB of B at fixed times. -/
theorem field_of (hD : D.Good) (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    (hB : ∀ (k : Fin J) s x, 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (law b ε P hor d J c R₀ N))
    {z : E → ℂ} (hρ : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hτ : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    {l a : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) (ha : ∀ e, Op (a e) = Je D.bF e)
    (hz : ∀ e, z (a e) = -1)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K) (ho : ∀ e, |o e| ≤ K)
    {hs : Link d × Fin J → ℝ} {ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1} {α ι : Type} [Countable α]
    {B : J86.Book d J α} {U : J86.E.Shifts J} {ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι}
    {cs : J86D.Join.Costs} (hM : Match (J := J) (P := P) (c := c) (R₀ := R₀) (N := N) q h₂ hs ht B U ev f o l a cs ρ τ)
    (r₀ : ℝ) (e1 : 2 * dErr d K η ≤ cs.sample)
    (e3 : 2 * Nn d * (K^2 * η) < Nn d * (D.τ*J)) (e4 : (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J)) :
    FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs
      (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) := by
  refine ⟨⟨densityMoment q h₂ hD h hB f o hK hf ho r₀ e1 hs ht, fun z => hM.adm z⟩, ?_, ?_⟩
  · set g := (Nn d * (D.τ*J) - 2 * Nn d * (K^2 * η)) / 2 with hg
    have g0 : 0 < g := by rw [hg]; linarith
    obtain ⟨m, ⟨Y, R, hY, hR, hm⟩, hc⟩ := ((hM.third g g0).and_eventually (close3 hD h hK hf ho hl g0 r₀)).exists
    refine ⟨Y, R, hY, hR, ?_⟩
    have := (abs_le.mp hc).2
    linarith
  · set g := (Nn d * (D.τ*J) - (2 * Nn d)^2 * (K^2 * η)) / 2 with hg
    have g0 : 0 < g := by rw [hg]; linarith
    obtain ⟨m, ⟨X, hX, hm⟩, hc⟩ := ((hM.fourth g g0).and_eventually (close4 hD h hK hf ho ha g0)).exists
    obtain ⟨s0, s1⟩ := split4 hD h₂ h hρ hτ f o hz m (hM.int4 m)
    refine ⟨V84S.S4 b ε P hor c R₀ ρ τ N f o a m, X, ae_of_all _ s0, hX, ?_⟩
    have := (abs_le.mp hc).1
    rw [s1] at this
    change _ - ((∫ γ, _ ∂law b ε P hor d J c R₀ N) + _) ≤ Nn d * (D.τ*J)
    linarith
end C

/-! ### integrability from a version that is tame -/
section I
open Function
open FH.W13.Phys (nE int_four cut_probes)
variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {N : ℕ} {B : ℝ}

variable (b ε P hor d J c R₀ N) in
/-- at the retained histories the potential agrees with a measurable bounded function -/
def TameT (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∃ Φ : HB d J → Jet (Coord T (Pl d) E), Jet.Coord Φ ∧ (∃ m : ℝ, ∀ γ, (Φ γ).mass ≤ m) ∧
    ∀ γ ∈ RQ.Tq d J, (potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ = Φ γ

theorem tameT_of {A : ℝ} {r : Readout J T} {h : ℕ → ℝ} (o : RQ.KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    TameT b ε P hor d J c R₀ N r ρ τ :=
  ⟨_, RQ.potO_meas o, ⟨_, fun γ => RQ.potO_sum o _ γ ∅⟩, fun γ hγ => by
    unfold RQ.potO; rw [RQ.cutJ_on, if_pos hγ]⟩

/-- growth of degree at most four is integrable under the law -/
theorem intT (hD : D.Good) (h₂ : 2 ≤ d) {r : Readout J T} (hT : TameT b ε P hor d J c R₀ N r ρ τ) (hτ : 0 ≤ P.τ)
    (hi : EffInt b ε P hor d J c R₀ r ρ τ N) (hZ : 0 < Zeff b ε P hor d J c R₀ N) {k : ℕ} (hk : k ≤ 4)
    {X : HB d J → ℂ} (h : Gr k X) : Integrable X (law b ε P hor d J c R₀ N) := by
  obtain ⟨Φ, -, ⟨m, hM⟩, hE⟩ := hT
  obtain ⟨hX, K, h0, h⟩ := h.up hk
  set Z := Zeff b ε P hor d J c R₀ N
  let w : HB d J → ℝ := fun γ => Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Z
  have wm : AEMeasurable w (muB P J 0 ∅) := (exp_ae hD h₂ hi).div_const _
  have w0 : ∀ γ, 0 ≤ w γ := fun γ => by positivity
  have wl (γ) (hγ : γ ∈ RQ.Tq d J) : w γ ≤ Real.exp m / Z := by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
    have e : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ =
        Jet.zeroProbe ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
      have h1 := zero_WJ b ε P hor d J c R₀ r ρ τ N γ
      have h2 : Jet.zeroProbe (bareJ d J r ρ γ) = 0 := by
        unfold bareJ
        rw [map_add, map_sum, zero_linear, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [logJ, map_sub, map_add, map_mul, map_pow, zero_linear]; norm_num
      rw [← h1]; unfold WJ; rw [map_add, h2, zero_add]
    rw [e, hE γ hγ]
    exact (Complex.re_le_norm _).trans ((zero_le_mass _).trans (hM γ))
  have hl : law b ε P hor d J c R₀ N = (muB P J 0 ∅).withDensity fun γ : HB d J => ((w γ).toNNReal : ENNReal) := rfl
  rw [hl, integrable_withDensity_iff_integrable_smul₀ wm.real_toNNReal]
  refine (int_four (d := d) (J := J) hτ (Real.exp m / Z * K) 1).mono'
    ((wm.real_toNNReal.smul hX.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [RQ.Tq_ae P d J] with γ hγ
  change ‖((w γ).toNNReal : ℝ) • X γ‖ ≤ _
  rw [Real.coe_toNNReal _ (w0 γ), norm_smul, Real.norm_eq_abs, abs_of_nonneg (w0 γ), mul_assoc, one_mul]
  exact mul_le_mul (wl γ hγ) (h γ) (norm_nonneg _) (by positivity)

/-- blocks of a tame version -/
theorem blk_gr {Φ : HB d J → Jet (Coord T (Pl d) E)} (hF : Jet.Coord Φ) {m : ℝ} (hm : ∀ γ, (Φ γ).mass ≤ m)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (S : Finset (Fin 4)) : Gr 0 fun γ : HB d J => blk p (Φ γ) S := by
  obtain ⟨C, h0, h⟩ := probes_bound p ((List.finRange 4).filter (· ∈ S))
  refine ⟨blk_meas hF p S, C * |m|, by positivity, fun γ => ?_⟩
  rw [pow_zero, mul_one]
  exact (h _ _).trans (mul_le_mul_of_nonneg_left ((hm γ).trans (le_abs_self m)) h0)

/-- **Every joining term is integrable.** -/
theorem item_intT (hD : D.Good) (h₂ : 2 ≤ d) {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J}
    (hT : TameT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ) (hτ : 0 ≤ P.τ)
    (hi : EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N) (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (hm : ∀ a e, Measurable fun s => ρ s a e) (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hB : 0 ≤ B)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (o1 o3 : ℂ) (n : Fin 11) :
    Integrable (fun γ => item p o1 o3 (dens d J (Readout.sample u hu) γ) (V84Z.slope d J ρ γ)
      ((potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅) n) (law b ε P hor d J c R₀ N) := by
  have hT' := hT
  obtain ⟨Φ, hF, ⟨m, hM⟩, hE⟩ := hT
  have w := blk_gr (d := d) (J := J) hF hM p
  have A := (sl_gr (J := J) (d := d) hm ho hB (p 0)).add ((w {0}).up zero_le_one)
  have A' := (sl_gr (J := J) (d := d) hm ho hB (p 2)).add ((w {2}).up zero_le_one)
  have R := ((rd_gr u hu (p 1)).add (w {1})).add (Gr.const o1)
  have R' := ((rd_gr u hu (p 3)).add (w {3})).add (Gr.const o3)
  have AA := (sl2_gr (J := J) (d := d) hm ho hB (p 0) (p 2)).neg.add ((w {0,2}).up zero_le_one)
  have go {k : ℕ} (hk : k ≤ 4) {X : HB d J → ℂ} (h : Gr k X) := intT hD h₂ hT' hτ hi hZ hk h
  have main : Integrable (fun γ => item p o1 o3 (dens d J (Readout.sample u hu) γ) (V84Z.slope d J ρ γ) (Φ γ) n)
      (law b ε P hor d J c R₀ N) := by
    fin_cases n
    · exact go (by norm_num) ((AA.mul R).mul R')
    · exact go (by norm_num) (((w {1,3}).mul A).mul A')
    · exact go (by norm_num) (((w {0,3}).mul R).mul A')
    · exact go (by norm_num) (((w {1,2}).mul A).mul R')
    · exact go (by norm_num) (AA.mul (w {1,3}))
    · exact go (by norm_num) ((w {0,3}).mul (w {1,2}))
    · exact go (by norm_num) ((w {0,1,2}).mul R')
    · exact go (by norm_num) ((w {0,2,3}).mul R)
    · exact go (by norm_num) ((w {0,1,3}).mul A')
    · exact go (by norm_num) ((w {1,2,3}).mul A)
    · exact go (by norm_num) (w {0,1,2,3})
  refine main.congr ?_
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
  rw [hE γ hγ]

theorem I4_intT (hD : D.Good) (h₂ : 2 ≤ d) {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {η : ℝ}
    (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    (hp : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hm : ∀ a e, Measurable fun s => ρ s a e) (hB : 0 ≤ B)
    (hT : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), TameT b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hτ : 0 ≤ P.τ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m s s' e e' k k' n) :
    Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k k' n) (law b ε P hor d J c R₀ N) := by
  refine item_intT hD h₂ (hT m _ (u4_mem J m s s' k k')) hτ (h.int (m^2) _ (bins (J := J) (m^2)) _ (u4_mem J m s s' k k'))
    (RequestT.Zpos h) (fun x i => ?_) (fun t x => ?_) hB _ _ _ n
  · exact Measurable.ite (bin_meas _ _ i.1) (hm x i.2) measurable_const
  · exact FH.W13.Phys.disj_sum (bins (J := J) (m^2)).disj t (ρ t x) hB (hp t x)

/-- B at a fixed time is almost everywhere measurable -/
theorem B_measT (hD : D.Good) (h₂ : 2 ≤ d) (hT : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      TameT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ) (k : Fin J) (s : ℝ) (x : HI.Site d) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    AEStronglyMeasurable (fun γ : HB d J => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (law b ε P hor d J c R₀ N) := by
  let f : HI.Site d → ℝ := Pi.single x 1
  let p : Fin 4 → Coord Bool (Pl d) E → ℂ := fun _ => V84Z.row f false
  have hu := uv_mem (J := J) k.isLt ⟨h0, h1⟩
  obtain ⟨Φ, hF, ⟨m, hM⟩, hE⟩ := hT _ hu
  have g := ((rd_gr (uv k s) hu (p 1)).add (blk_gr (d := d) (J := J) hF hM p {1})).1
  refine (Complex.measurable_re.comp g).aestronglyMeasurable.congr ?_
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
  have e := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
    k.isLt ⟨h0, h1⟩ hu false rfl f 1 p rfl γ
  rw [hE γ hγ] at e
  change Complex.re (_ + _) = _
  rw [e]
  simp [f, Pi.single_apply]
end I

section K
variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}
  (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- **`Q84.Field` from `RequestT`, `Probes`, `TameT` and `Kernels`.** -/
theorem field_close (hD : D.Good) (hτ₀ : 0 ≤ P.τ)
    (h : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {T' : Type} [Fintype T'] {r : Readout J T'} {B₀ : ℝ} (hp : Interface.Probes b ε hor d J r ρ τ B₀)
    (hT : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), TameT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ ∧
      ∀ m : ℕ, TameT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    {z : E → ℂ} (hρ : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hτ : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    {l a : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) (ha : ∀ e, Op (a e) = Je D.bF e)
    (hz : ∀ e, z (a e) = -1)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K) (ho : ∀ e, |o e| ≤ K)
    {hs : Link d × Fin J → ℝ} {ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1} {α ι : Type} [Countable α]
    {B : J86.Book d J α} {U : J86.E.Shifts J} {ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι}
    {cs : J86D.Join.Costs} (hM : V84S.Kernels (J := J) (P := P) (c := c) (R₀ := R₀) (N := N) q h₂ hs ht B U ev f o l a cs ρ τ)
    (r₀ : ℝ) (e1 : 2 * dErr d K η ≤ cs.sample)
    (e3 : 2 * Nn d * (K^2 * η) < Nn d * (D.τ*J)) (e4 : (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J)) :
    FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs
      (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) :=
  field_of q h₂ hD h (fun k s x h0 h1 => B_measT hD h₂ (fun u hu => (hT u hu).1) k s x h0 h1)
    hρ hτ hl ha hz hK hf ho
    ⟨hM.adm, hM.third, I4_intT hD h₂ h hp.ord hp.ordm (zero_le_one.trans hp.one) (fun m u hu => (hT u hu).2 m) hτ₀ f o a, hM.fourth⟩
    r₀ e1 e3 e4
end K
end FH.V84KF
#print axioms FH.V84KF.tameT_of
#print axioms FH.V84KF.field_close

