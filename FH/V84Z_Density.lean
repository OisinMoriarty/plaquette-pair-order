/-
V84Z_Density. The second density moment and the sharp ratio of partition
functions, from `Interface.H7` for the exact jet `zex` of the model.
CONDITIONAL on: H7 (open), EffInt (open), measurability of the scalar
potential (hypothesis hm).
-/
import FH.V84Z_Exact
import FH.V84Z_Terms
import FH.V84_Third
import FH.HR_Brk
import FH.HX_TO
import FH.HX_I1
import FH.HX_TI
import FH.C86_Interface

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84Z
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

/-- density of both layers at a site -/
def nn2 (x : HI.Site d) : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ := l1 (nF x) + l2 (nF x)

/-- **The exact source of the model.** The unit cell of the path has length
D.τ; `O r e` is the operator of the event probe e at time r. -/
def model (D : Local) (ε μ : ℝ) (d J : ℕ) [NeZero d] (u : T → ℝ)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) :
    Src (Fock d × Fock d) T (Pl d) E where
  β := D.τ * J
  Y := two (Hmu D d ε μ)
  N y := nn2 d ((vP d).symm y)
  s t := D.τ * u t
  O := O

/-- one coefficient is below the mass -/
theorem zero_le_mass {α : Type} [Fintype α] (A : Jet α) : ‖Jet.zeroProbe A‖ ≤ A.mass :=
  Finset.single_le_sum (f := fun u => ‖A u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Slot.vacant)

section
variable {b ε P hor d J c R₀ ρ τ} {μ : ℝ} {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J}
  {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}

theorem model_ok (hD : D.Good) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J)
    (hO : ∀ e i j, Measurable (fun r => O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖O r e i j‖ ≤ C) :
    (model D ε μ d J u O).Ok where
  pos := mul_pos hD.τpos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J))
  herm := two_herm (Hmu_herm D d ε μ)
  samp t := ⟨mul_nonneg hD.τpos.le (hu t).1, mul_le_mul_of_nonneg_left (hu t).2 hD.τpos.le⟩
  slope := hO

/-- **Sharp ratio.** Its error is η itself, so η ≤ N^-40 is enough. -/
theorem ratio (hZ : (model D ε μ d J u O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O)))
    (hr : Jet.zeroProbe (effJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N) =
      (Zeff b ε P hor d J c R₀ N : ℂ)) :
    |pf (D.τ * J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N - 1| ≤ η := by
  have h := (zero_le_mass _).trans h7.2.2
  rw [map_sub, zex_zero hZ, hr] at h
  have e : (gexp (model D ε μ d J u O).β (model D ε μ d J u O).Y).trace =
      (pf (D.τ * J) (two (Hmu D d ε μ)) : ℂ) := by
    have := gib_one (two_herm (Hmu_herm D d ε μ)) (D.τ * J)
    unfold HI.gib at this
    rw [mul_one, div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr
      (pf_pos (two_herm (Hmu_herm D d ε μ)) _).ne')] at this
    exact this
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rw [div_sub_one h7.1.ne', abs_div, abs_of_pos h7.1, div_le_iff₀ h7.1]
  exact h

/-- rows of the test function -/
def row (f : HI.Site d → ℝ) (t : T) : Coord T (Pl d) E → ℂ
  | .inl (t',y) => if t' = t then (f ((vP d).symm y) : ℂ) else 0
  | .inr _ => 0

theorem row_sum (f : HI.Site d → ℝ) (t : T) (F : Pl d → ℂ) :
    ∑ y, row (E := E) f t (.inl (t,y)) * F y = ∑ x, (f x : ℂ) * F (vP d x) := by
  rw [← (vP d).sum_comp]
  simp [row]

theorem rd_row (f : HI.Site d → ℝ) (t : T) (F : T → Pl d → ℂ) :
    rd (row (E := E) f t) F = ∑ x, (f x : ℂ) * F t (vP d x) := by
  unfold rd
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [row, h]) (by simp), row_sum]

/-- the operator read by a row with offset -a -/
def rowop (f : HI.Site d → ℝ) (a : ℝ) : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ :=
  ∑ x, (f x : ℂ) • nn2 d x - (a : ℂ) • 1

/-- **Exact density moment**: offsets of any size included. -/
theorem con_density (hZ : (model D ε μ d J u O).Ok) (t : T) (f : HI.Site d → ℝ) (a : ℝ) :
    con ![0, row f t, 0, row f t] ![1, -(a:ℂ), 1, -(a:ℂ)] (zex (model D ε μ d J u O)) =
      (gexp (D.τ * J) (two (Hmu D d ε μ)) * (rowop f a * rowop f a)).trace := by
  have hop (r : ℝ) : (Kd.at t).op (model D ε μ d J u O) (row f t) (-(a:ℂ)) r = rowop f a := by
    change ∑ y, row (E := E) f t (.inl (t,y)) • nn2 d ((vP d).symm y) + (-(a:ℂ)) • 1 = _
    unfold rowop
    rw [← (vP d).sum_comp]
    simp [row, sub_eq_add_neg]
  rw [con_zex hZ ![.no, .at t, .no, .at t] _ _ (by
    intro i
    fin_cases i
    · exact fun _ => rfl
    · exact ⟨fun _ => rfl, fun t' x h => by simp [row, h]⟩
    · exact fun _ => rfl
    · exact ⟨fun _ => rfl, fun t' x h => by simp [row, h]⟩)]
  have e (r : R4) : lord (model D ε μ d J u O).β (model D ε μ d J u O).Y
      (fun i => ((![.no, .at t, .no, .at t] : Fin 4 → Kd T) i).op (model D ε μ d J u O)
        ((![0, row f t, 0, row f t] : Fin 4 → Coord T (Pl d) E → ℂ) i)
        ((![1, -(a:ℂ), 1, -(a:ℂ)] : Fin 4 → ℂ) i) (quad ℝ r i))
      (fun i => ((![.no, .at t, .no, .at t] : Fin 4 → Kd T) i).tm (model D ε μ d J u O) (quad ℝ r i)) =
      (gexp (D.τ * J) (two (Hmu D d ε μ)) * (rowop f a * rowop f a)).trace := by
    refine Eq.trans ?_ (lord_same hZ.herm (D.τ * J) (D.τ * u t) (rowop f a) (rowop f a))
    congr 1
    · funext i
      fin_cases i
      · simp [Kd.op]
      · exact hop _
      · simp [Kd.op]
      · exact hop _
    · funext i
      fin_cases i <;> rfl
  simp only [e]
  have hp : (nu fun i => ((![.no, .at t, .no, .at t] : Fin 4 → Kd T) i).ms (model D ε μ d J u O)).real
      Set.univ = 1 := by
    simp [nu, Kd.ms, Measure.real]
  rw [integral_const, hp, one_smul]

/-- **Density moment of the law against the Gibbs state.** The offset a may
have size N^5; K bounds the row and the offset. -/
theorem density (hD : D.Good) (h₂ : 2 ≤ d) (hZ : (model D ε μ d J u O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O)))
    (hi : EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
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
  have law := (con_law b ε P hor d J c R₀ (Readout.sample u hu) ρ τ hD h₂ N hi h7.1 hm p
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
        · simp [row]; linarith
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

/-- vacant coefficient of effJ -/
theorem zero_effJ (hD : D.Good) (h₂ : 2 ≤ d) {r : Readout J T} (hi : EffInt b ε P hor d J c R₀ r ρ τ N) :
    Jet.zeroProbe (effJ b ε P hor d J c R₀ r ρ τ N) = (Zeff b ε P hor d J c R₀ N : ℂ) := by
  have hc (A : Jet (Coord T (Pl d) E)) : con 0 1 A = Jet.zeroProbe A := by
    rw [con_eq, Finset.sum_eq_single (Slot.vacant : Slot (Coord T (Pl d) E))]
    · simp [coef, Slot.vacant, Jet.zeroProbe]
    · intro v _ hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hq]; rfl), zero_mul]
    · simp
  rw [← hc, effJ_exp, (con_int _ hi 0 1).1]
  unfold Zeff
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun γ => ?_)
  change con 0 1 (expJ _) = _
  rw [hc, zero_exp, zero_WJ]
  have := scal_real b ε P hor d J c R₀ hD h₂ N γ
  change _ = ((Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re : ℝ) : ℂ)
  rw [Complex.ofReal_exp]
  congr 1
  exact Complex.ext rfl this

theorem rowop_field (f : Link d → HI.Site d → ℝ) (a : Link d → ℝ) (e : Link d) :
    rowop (f e) (a e) = Wfld f a e := rfl

theorem rowop_size {f : HI.Site d → ℝ} {a K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (ha : |a| ≤ K) :
    opN (rowop f a) ≤ K * (6 * Nn d + 1) := by
  have h1 (x : HI.Site d) : opN ((f x : ℂ) • nn2 d x) ≤ K * 6 := by
    refine (opN_smul' _ _).trans ?_
    rw [Complex.norm_real]
    refine mul_le_mul (hf x) ?_ (opN_nonneg _) (by linarith)
    exact (FH.HR.opN_add _ _).trans (by
      have := (opN_l1 (nF x : FOp d)).trans (nF_le x)
      have := (opN_l2 (nF x : FOp d)).trans (nF_le x)
      linarith)
  have h2 : opN (∑ x, (f x : ℂ) • nn2 d x) ≤ Nn d * (K * 6) := by
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_))
    simp [Nn, _root_.sq]
  have h3 : opN ((-(a:ℂ)) • (1 : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)) ≤ K := by
    refine (opN_smul' _ _).trans ?_
    rw [norm_neg, Complex.norm_real]
    exact (mul_le_mul ha opN_one (opN_nonneg _) (by linarith)).trans (by simp)
  have e : rowop f a = ∑ x, (f x : ℂ) • nn2 d x + (-(a:ℂ)) • 1 := by
    simp [rowop, sub_eq_add_neg]
  rw [e]
  exact (FH.HR.opN_add _ _).trans (by linarith)

/-- **Density moment with the Gibbs normalization**, in the form used by
`J86S.DensityMoment.moment` (both signs). With K = Nn^5 and η ≤ Nn^-40 the
error is of order Nn^-28. -/
theorem density_gibbs (hD : D.Good) (h₂ : 2 ≤ d) (hZ : (model D ε μ d J u O).Ok)
    (h7 : H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O)))
    (hi : EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (t : T) {f : HI.Site d → ℝ} {a K : ℝ} (hK : 1 ≤ K) (hf : ∀ x, |f x| ≤ K) (ha : |a| ≤ K) :
    let p : Fin 4 → Coord T (Pl d) E → ℂ := ![0, row f t, 0, row f t]
    let Φ := fun γ : HB d J => (potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅
    let R := fun γ : HB d J => ∑ x, (f x : ℂ) * ((vl γ.1 (vP d x) (u t)).n : ℝ)
    ‖(∫ γ, (R γ + blk p (Φ γ) {1} - a) * (R γ + blk p (Φ γ) {3} - a) + blk p (Φ γ) {1,3}
        ∂law b ε P hor d J c R₀ N) -
      HI.gib (D.τ * J) (two (Hmu D d ε μ)) (rowop f a * rowop f a)‖ ≤
        (K^2 + (K * (6 * Nn d + 1))^2) * η := by
  intro p Φ R
  have h1 := density hD h₂ hZ h7 hi hm t hK hf ha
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
end
end FH.V84Z
#print axioms FH.V84Z.ratio
#print axioms FH.V84Z.con_density
#print axioms FH.V84Z.density
#print axioms FH.V84Z.zero_effJ
#print axioms FH.V84Z.density_gibbs
