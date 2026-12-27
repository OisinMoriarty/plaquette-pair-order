/-
FH.W13_EffInt. Integrability of the probed path integrand over the whole torus: exponential moments of the number of
events, polynomial growth of the bare factor, bounded factor of the potential. No smallness.
-/
import FH.W13_Torus
import FH.V84Z_Law
import FH.PF_Tot
import FH.HY_Mom
import FH.C86B_Bare
import FH.C86B_Closed
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical
open FHG (er)

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]

/-- number of events -/
def nE (ω : Hs d) : ℕ := ω.1.1

theorem nE_hc (α : FH.PA.KT d) {n : ℕ} (ev : Fin n → EvT d) (t) : nE (FH.PD.hc [] α ev t) = n := by
  have h := (FH.PF.acs_hc [] α ev t).length_eq
  unfold acs at h
  simpa [nE] using h

theorem mom_n {P : Params} (hτ : 0 ≤ P.τ) :
    ∫⁻ ω : HB d J, er (Real.exp (nE ω.1)) ∂muB P J 0 ∅ ≠ ⊤ := by
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have mH : Measurable fun ω : Hs d => er (Real.exp (nE ω)) := FH.PD.nm_meas fun c => er (Real.exp (c.1:ℝ))
  have u0 : unB (∅ : Finset (MkB d J)) = [] := by simp [unB]
  rw [FH.PF.muL_eq, FH.PF.muL_lint P 0 _ mH, u0]
  have k : ∀ (α : FH.PA.KT d) (n : ℕ), (∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J,
      ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P 0 (ω.1.2.2 i)) *
        Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (nE ω))) (FH.PD.hc [] α ev t)) ≤
      er ((Fintype.card (EvT d) * (10 * P.τ * Real.exp 1) * J) ^ n / n.factorial) * er (Real.exp (FH.PF.eB P d J)) := by
    intro α n
    have b : ∀ ev : Fin n → EvT d, (∫⁻ t in AR.Simp n J,
        ({ω : Hs d | Can J ω} ∩ {ω | cls J ω}).indicator (fun ω => er ((∏ i, am P 0 (ω.1.2.2 i)) *
          Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True)) * er (Real.exp (nE ω))) (FH.PD.hc [] α ev t)) ≤
        er ((10 * P.τ * Real.exp 1) ^ n * Real.exp (FH.PF.eB P d J)) * er ((J:ℝ) ^ n / n.factorial) := by
      intro ev
      refine FH.PF.int_bd J0 _ _ (FH.PD.hc [] α ev) _ fun t => ?_
      have h := FH.PF.dens_le (J := J) hτ (le_refl 0) zero_le_one false (y := 0) (by simp) [] (by simp) α ev t
      have w : ∀ ω : Hs d, ‖wT P false J 0 ω‖ₑ = 1 := fun ω => by rw [FH.HY.w_0]; simp
      rw [w, mul_one] at h
      refine (mul_le_mul_right' h _).trans (le_of_eq ?_)
      have en : Real.exp (nE (FH.PD.hc [] α ev t)) = Real.exp 1 ^ n := by rw [nE_hc, ← Real.exp_nat_mul, mul_one]
      rw [en]
      change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    refine (Finset.sum_le_sum fun ev _ => b ev).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    exact FH.PF.cnst _ n (by positivity) J0 (Real.exp_pos _).le
  refine ne_top_of_le_ne_top ?_ (Finset.sum_le_sum fun α _ => ENNReal.tsum_le_tsum (k α))
  refine ENNReal.sum_ne_top.2 fun α _ => ?_
  rw [ENNReal.tsum_mul_right, FH.R6.exp_sum _ (by positivity)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- every polynomial of degree four in the number of events is integrable -/
theorem int_four {P : Params} (hτ : 0 ≤ P.τ) (K a : ℝ) :
    Integrable (fun ω : HB d J => K * (a * (1 + nE ω.1))^4) (muB P J 0 ∅) := by
  have m : Measurable fun ω : HB d J => Real.exp (nE ω.1) :=
    (FH.PD.nm_meas fun c => Real.exp (c.1:ℝ)).comp measurable_subtype_coe
  have h1 : Integrable (fun ω : HB d J => Real.exp (nE ω.1)) (muB P J 0 ∅) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_top_iff_ne_top.2 (mom_n (d := d) (J := J) hτ))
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

/-- the actual density path in the readout norm -/
theorem dens_total {r : Readout J T} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|) {ω : Hs d} (hc : Can J ω) (hl : cls J ω) :
    ∑ x, rnorm r (fun u => ((vl ω x u).n : ℝ)) ≤ B * (2 * J * Fintype.card (Pl d) + 4 * nE ω) := by
  have row : ∀ x : Pl d, rnorm r (fun u => ((vl ω x u).n : ℝ)) ≤ B * (2 * J + ∑ i, |((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ)|) := by
    intro x
    refine (rnorm_step r (NeZero.pos J) hB hr _ ((vl ω x 0).n : ℝ) (fun i => ((R6.dA (ω.1.2.2 i) x : ℤ) : ℝ))
      (fun i => Set.Ici (ω.2 i)) (fun i => isUpperSet_Ici _) fun u h0 h1 => ?_).trans ?_
    · have h := FH.C86B.bareB_prefix hc hl x u
      unfold FH.C86B.bareB at h
      rw [sub_eq_iff_eq_add'] at h
      rw [h]
      simp only [Set.indicator_apply, Set.mem_Ici, dnx_eq]
    · refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hB
      refine (Finset.sum_le_card_nsmul _ _ 2 fun k _ => let_two _).trans ?_
      rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  refine (Finset.sum_le_sum fun x _ => row x).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
  refine add_le_add (le_of_eq (by ring)) ?_
  refine (Finset.sum_le_card_nsmul _ _ 4 fun i _ => dA_total (hc.gd i) Finset.univ).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact le_of_eq rfl

/-- slopes at the ordinary events -/
def slp (d J : ℕ) [NeZero d] (ρ : ℝ → Ac d → E → ℂ) (ω : Hs d) (i : Fin ω.1.1) : E → ℂ :=
  match ω.1.2.2 i with | .inl a => ρ (ω.2 i) (.inl a) | .inr _ => 0

theorem whole_mass {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) {γ : HB d J} (hl : cls J γ.1) :
    (Interface.wholeJ d J r ρ γ).mass ≤ 3 * Real.exp 1 * ((4*B*(2 * J * Fintype.card (Pl d) + 4)) * (1 + nE γ.1))^4 := by
  have hB := hp.one
  have hN : (0:ℝ) ≤ 2 * J * Fintype.card (Pl d) := by positivity
  have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  have h0 : 2 * (J:ℝ) * Fintype.card (Pl d) + 4 * nE γ.1 ≤ (2 * J * Fintype.card (Pl d) + 4) * (1 + nE γ.1) := by nlinarith
  have hC : 1 ≤ (4*B*(2 * J * Fintype.card (Pl d) + 4)) * (1 + nE γ.1) := by
    have a1 : (1:ℝ) ≤ 4*B*(2 * J * Fintype.card (Pl d) + 4) := by nlinarith
    nlinarith
  have h := path_mass (T := T) (E := E) (d := d) (ι := Fin γ.1.1.1) hC 1
    (fun t x => (r.read t fun u => ((vl γ.1 x u).n : ℝ))) (fun _ => 1) (slp d J ρ γ.1) (fun _ => by simp) (by
      have k := dens_total (zero_le_one.trans hB) hp.read γ.2 hl
      unfold rnorm at k
      rw [Finset.sum_comm] at k
      refine (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left h0 (zero_le_one.trans hB))) (by norm_num)).trans (le_of_eq (by ring))) (by
      have k : ∀ i, ∑ e, ‖slp d J ρ γ.1 i e‖ ≤ B := by
        intro i
        unfold slp
        rcases γ.1.1.2.2 i with v | v
        · exact hp.ord _ _
        · simpa using zero_le_one.trans hB
      have k2 := Finset.sum_le_card_nsmul Finset.univ _ B fun i _ => k i
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k2
      have k3 : ∑ i, ∑ e, ‖slp d J ρ γ.1 i e‖ ≤ nE γ.1 * B := k2
      have : (nE γ.1 : ℝ) * B ≤ B * (2 * J * Fintype.card (Pl d) + 4) * (1 + nE γ.1) := by
        have : (0:ℝ) ≤ B * nE γ.1 := by positivity
        have : 0 ≤ B * (2 * J * Fintype.card (Pl d)) := by positivity
        have : 0 ≤ B * (2 * J * Fintype.card (Pl d)) * nE γ.1 := by positivity
        nlinarith
      linarith)
  rw [norm_one, one_mul] at h
  exact h

theorem whole_meas {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) : Jet.Coord (Interface.wholeJ d J r ρ) := by
  have h : Jet.Coord fun ω : Hs d => pathJ (T := T) (X := Pl d) 1 (fun t x => r.read t fun u => ((vl ω x u).n : ℝ))
      (fun _ => 1) (slp d J ρ ω) 0 := by
    intro s
    refine hs_meas fun c => ?_
    have m1 : ∀ t x, Measurable fun p : Fin c.1 → ℝ => r.read t fun u => ((vl (⟨c,p⟩ : Hs d) x u).n : ℝ) := by
      intro t x
      have h1 : Measurable (Function.uncurry fun (p : Fin c.1 → ℝ) u => ((vl (⟨c,p⟩ : Hs d) x u).n : ℝ)) :=
        (measurable_of_countable (fun l : Letter => (l.n : ℝ))).comp (let_m fun l => vl_j c x measurable_fst measurable_snd l)
      have h2 : ∀ (p : Fin c.1 → ℝ) (u : ℝ), |((vl (⟨c,p⟩ : Hs d) x u).n : ℝ)| ≤ 6 := fun p u => (let_two _).trans (by norm_num)
      exact hp.readm _ h1 h2 t
    have m2 : ∀ (i : Fin c.1) e, Measurable fun p : Fin c.1 → ℝ => slp d J ρ (⟨c,p⟩ : Hs d) i e := by
      intro i e
      have h1 : ∀ p : Fin c.1 → ℝ, slp d J ρ (⟨c,p⟩ : Hs d) i e =
          (match c.2.2 i with | .inl v => ρ (p i) (.inl v) e | .inr _ => 0) := by
        intro p
        unfold slp
        dsimp only
        cases c.2.2 i <;> rfl
      simp only [h1]
      cases c.2.2 i with
      | inl v => exact (hp.ordm _ e).comp (measurable_pi_apply i)
      | inr v => exact measurable_const
    exact path_coord (Ω := Fin c.1 → ℝ) (ι := Fin c.1)
      (f := fun p t x => r.read t fun u => ((vl (⟨c,p⟩ : Hs d) x u).n : ℝ))
      (g := fun p => slp d J ρ (⟨c,p⟩ : Hs d)) m1 m2 s
  exact Jet.Coord.via h measurable_subtype_coe fun _ => rfl

theorem exp_mass {α : Type} [Fintype α] {A : Jet α} {m : ℝ} (h : A.mass ≤ m) :
    (FH.C86Z.expJ A).mass ≤ Real.exp m * ∑ n ∈ Finset.range 5, ‖(n.factorial : ℂ)⁻¹‖ * m^n := by
  have h0 := Jet.mass_nn A
  refine (mass_expJ A).trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (pow_nonneg h0 n)) (Real.exp_pos _).le)
  · refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (le_trans ?_ h))
    exact Finset.single_le_sum (f := fun u => ‖A u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  · exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h n) (norm_nonneg _)

/-- the integrand of the effective jet is integrable, for any regular potential with a finite sum at each site -/
theorem int_whole {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (hτ : 0 ≤ P.τ) {F : HB d J → Jet (Coord T (Pl d) E)} (hF : Jet.Coord F)
    {m : ℝ} (hm : ∀ γ, (F γ).mass ≤ m) :
    IntJ (muB P J 0 ∅) fun γ => Interface.wholeJ d J r ρ γ * FH.C86Z.expJ (F γ) := by
  intro u
  have me := ((whole_meas hp).mul hF.exp) u
  let K := Real.exp m * ∑ n ∈ Finset.range 5, ‖(n.factorial : ℂ)⁻¹‖ * m^n
  refine (int_four (d := d) (J := J) hτ (3 * Real.exp 1 * K) (4*B*(2 * J * Fintype.card (Pl d) + 4))).mono' me.aestronglyMeasurable ?_
  filter_upwards [FH.C86B.closed_muB (J := J) P (∅ : Finset (MkB d J))] with γ hγ
  have h1 := whole_mass hp hγ.closes
  have h2 := exp_mass (hm γ)
  have h3 : ‖(Interface.wholeJ d J r ρ γ * FH.C86Z.expJ (F γ)) u‖ ≤ (Interface.wholeJ d J r ρ γ * FH.C86Z.expJ (F γ)).mass :=
    Finset.single_le_sum (f := fun u => ‖(Interface.wholeJ d J r ρ γ * FH.C86Z.expJ (F γ)) u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)
  refine h3.trans ((Jet.mass_mul _ _).trans ((mul_le_mul h1 h2 (Jet.mass_nn _) ((Jet.mass_nn _).trans h1)).trans (le_of_eq ?_)))
  ring

section torus
variable {c : Cst} {A R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ} {N : ℕ}

theorem pot_sum (o : Output b ε P hor d J c A R₀ r ρ τ h N) (X : Finset (RC d J)) (γ : HB d J) (G) :
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on X γ G).mass ≤ X.card := by
  obtain ⟨C₅,S⟩ := o.scal
  have s := (o.inv N le_rfl).site
  have h1 := (Site.on (M := pmC d J P hor) s X γ G).1
  exact h1.trans ((mul_le_mul_of_nonneg_left (S.small N) (Nat.cast_nonneg _)).trans (le_of_eq (mul_one _)))

/-- `Measured` of group B of H.13 (modules C86*), for every probe family -/
theorem measured (o : Output b ε P hor d J c A R₀ r ρ τ h N) (a) :
    Jet.Coord fun γ : HB d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ ∅ := by
  letI : MeasurableSpace (ML (pmC d J P hor)) := mGB d J
  exact ((o.inv N le_rfl).pr.meas a).comp (m := fun γ => (γ,∅)) (measurable_id.prodMk measurable_const)

theorem pot_meas (o : Output b ε P hor d J c A R₀ r ρ τ h N) :
    Jet.Coord fun γ : HB d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ := by
  letI : MeasurableSpace (ML (pmC d J P hor)) := mGB d J
  obtain ⟨C₅,S⟩ := o.scal
  exact (PotReg.on_meas S.hM (o.inv N le_rfl).pr Finset.univ).comp (m := fun γ => (γ,∅)) (measurable_id.prodMk measurable_const)

/-- **the integrand of `Interface.effJ` is integrable** -/
theorem eff_int (hp : ∃ B, Interface.Probes b ε hor d J r ρ τ B) (hτ : 0 ≤ P.τ) (o : Output b ε P hor d J c A R₀ r ρ τ h N) :
    IntJ (muB P J 0 ∅) fun γ => Interface.wholeJ d J r ρ γ *
      FH.C86Z.expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
  obtain ⟨B,hp⟩ := hp
  exact int_whole hp hτ (pot_meas o) fun γ => pot_sum o _ γ ∅
end torus

#print axioms mom_n
#print axioms eff_int
end FH.W13.Phys
