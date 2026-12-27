/-
FH.ER_Misc: weak duality of E.15(3) (line 1660), outright; a test of the encoding of (E18) on explicit data; tile averages (last step of E.14).
* `weak_dual`: `𝒥(ψ) ≤` cost of every feasible pair, for smooth `ψ` with the bounds of `K_λ` on the closed cube, all `0 ≤ λ ≤ ∞`;
* `Cl_const`: for `q = |z|²` and the flux `ℓ(u) = ∫ e·∇u` of a constant field, `𝒞_∞(ℓ) = |e|²/4` exactly (uses `Sob`);
* `avg_facts`: tile means keep the integral, do not increase the `L¹` norm, and keep the sign.
-/
import FH.ER_E15
import FH.E_Check
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

theorem conj_nn {q cq Cq} (h : E1 q cq Cq) (v : V) : 0 ≤ conj q v :=
  (by have := sq_nn v; have := h.Cpos; positivity : (0:ℝ) ≤ sq v / (4 * Cq)).trans (conj_lo h v)
theorem conj_int {q cq Cq} (h : E1 q cq Cq) {J : V → V} (hJ : L2v Q J) : IntegrableOn (fun x => conj q (J x)) Q ∧ cost q J = er (∫ x in Q, conj q (J x)) := by
  have i : IntegrableOn (fun x => conj q (J x)) Q := q_int (E1_conj h) hJ
  exact ⟨i, (ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => conj_nn h _)).symm⟩
/-- the reaction term -/
theorem react {ℓ J ν σ} (hF : Feas ℓ J ν) (hσ : SgnOk σ (ℓ one)) {lam : ℝ≥0∞} (hs : lam = ⊤ → ν.sgn σ) {ψ : V → ℝ} (hψ : Continuous ψ)
    (h1 : ∀ x ∈ bdry, σ * ψ x ≤ 0) (h2 : lam ≠ ⊤ → ∀ x ∈ bdry, -2 * lam.toReal ≤ σ * ψ x) : ν.int ψ ≤ if lam = ⊤ then 0 else lam.toReal * (ν.tv - |ℓ one|) := by
  have := ν.fp; have := ν.fn
  have ae : ∀ μ : Measure V, μ bdryᶜ = 0 → ∀ᵐ x ∂μ, x ∈ bdry := fun μ hμ => (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun x hx => not_not.1 hx
  split_ifs with hl
  · unfold SM.int
    rcases hσ.1 with h | h
    · rw [(hs hl).1 h]; simp only [integral_zero_measure, sub_zero]
      refine integral_nonpos_of_ae ((ae _ ν.sp).mono fun x hx => ?_); have := h1 x hx; rw [h, one_mul] at this; exact this
    · rw [(hs hl).2 h]; simp only [integral_zero_measure, zero_sub, neg_nonpos]
      refine integral_nonneg_of_ae ((ae _ ν.sn).mono fun x hx => ?_); have := h1 x hx; rw [h] at this; simp only [Pi.zero_apply]; linarith
  · set L := lam.toReal
    have hm := hF.mass
    have hb : ∀ x ∈ bdry, |ψ x + σ * L| ≤ L := fun x hx => by
      have a := h1 x hx; have b := h2 hl x hx
      rw [abs_le]; rcases hσ.1 with h | h <;> rw [h] at a b ⊢ <;> constructor <;> linarith
    have key : ∀ μ : Measure V, IsFiniteMeasure μ → μ bdryᶜ = 0 → |(∫ x, ψ x ∂μ) + σ * L * (μ Set.univ).toReal| ≤ L * (μ Set.univ).toReal := fun μ _ hμ => by
      have a := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => ψ x + σ * L) (C := L) ((ae μ hμ).mono fun x hx => hb x hx)
      rw [integral_add (sm_cont μ hμ hψ) (integrable_const _), integral_const, smul_eq_mul, Real.norm_eq_abs] at a
      rw [mul_comm (σ * L)]; exact a
    have k1 := (abs_le.1 (key ν.p ν.fp ν.sp)).2; have k2 := (abs_le.1 (key ν.n ν.fn ν.sn)).1
    unfold SM.int SM.tv
    have e : |ℓ one| = σ * ((ν.p Set.univ).toReal - (ν.n Set.univ).toReal) := by rw [hm, hσ.2]
    rw [e]; nlinarith
/-- **Weak duality** -/
theorem weak_dual {q cq Cq ℓ J ν σ} (hE : E1 q cq Cq) (hF : Feas ℓ J ν) (hσ : SgnOk σ (ℓ one)) {lam : ℝ≥0∞} (hs : lam = ⊤ → ν.sgn σ) {ψ : V → ℝ} (hψ : Smooth ψ)
    (h1 : ∀ x ∈ bdry, σ * ψ x ≤ 0) (h2 : lam ≠ ⊤ → ∀ x ∈ bdry, -2 * lam.toReal ≤ σ * ψ x) : er (Jo q ℓ ψ (grad ψ)) ≤ pc q ℓ lam J ν.tv := by
  have hg := L2v_cont (grad_cont' hψ)
  obtain ⟨i1, e1⟩ := conj_int hE hF.1
  have i2 := q_int hE hg
  have a : ip Q J (grad ψ) ≤ (∫ x in Q, conj q (J x)) + ∫ x in Q, q (grad ψ x) := by
    unfold ip; rw [← integral_add i1 i2]
    exact integral_mono (hF.1.dot hg) (i1.add i2) fun x => by have := le_conj hE (J x) (grad ψ x); simp only [Pi.add_apply]; linarith
  have b := react hF hσ hs hψ.continuous h1 h2
  have c := hF.2 ψ hψ
  have d : Jo q ℓ ψ (grad ψ) ≤ (∫ x in Q, conj q (J x)) + if lam = ⊤ then 0 else lam.toReal * (ν.tv - |ℓ one|) := by unfold Jo; linarith
  refine (ENNReal.ofReal_le_ofReal d).trans (ENNReal.ofReal_add_le.trans ?_)
  unfold pc; rw [e1]
  refine add_le_add le_rfl ?_
  split_ifs with hl
  · simp
  · unfold er; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hl]

/-! ## A constant field -/
theorem conj_sq (v : V) : conj sq v = sq v / 4 := by
  have h1 := conj_lo E1_sq v; have h2 := conj_hi E1_sq v
  rw [mul_one] at h1 h2; exact le_antisymm h2 h1
theorem volQ : volume.real Q = 1 := by
  have : Q = Set.univ.pi fun _ : Fin 3 => Set.Ioo (0:ℝ) 1 := by ext x; simp [Q, Set.mem_pi]
  rw [this, Measure.real, volume_pi_pi]; simp
theorem Cl_const (S : Sob) (e : V) : ∃ ℓ, Hm ℓ (nE e) ∧ ℓ one = 0 ∧ (∀ f, Smooth f → ℓ f = ∫ x in Q, dot e (grad f x)) ∧ Cl sq ℓ 1 ⊤ = er (sq e / 4) := by
  have hL : L2v Q fun _ => e := L2v_cont continuous_const
  have hd : DivFree Q fun _ => e := fun η hη => by
    unfold ip dot
    have i : ∀ i, IntegrableOn (fun x => e i * grad η x i) Q := fun i => ((grad_cont hη.1 i).integrableOn_Icc (a := (0:V)) (b := 1)).mono_set Q_Icc |>.const_mul _
    rw [integral_finset_sum _ fun k _ => i k]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := (const_W12 S 1).weak η hη k
    simp at this; rw [integral_const_mul, this, mul_zero]
  have hen : en Q (fun _ => e) = sq e := by unfold en; rw [setIntegral_const, volQ, one_smul]
  have hf : ∀ f, Smooth f → ip Q (fun _ => e) (gr f) = ∫ x in Q, dot e (grad f x) := fun f hf => ip_gr S (S.smW f hf)
  have h0 : ip Q (fun _ => e) (gr one) = 0 := by rw [ip_gr S (S.smW one smooth_one)]; exact ip_grad_one _
  refine ⟨fun u => ip Q (fun _ => e) (gr u), ?_, h0, hf, le_antisymm ?_ ?_⟩
  · have := HmOf S hL hd; rwa [hen] at this
  · refine (Cl_top_le (U := fun _ => e) ⟨hL, fun f hf' => (hf f hf').symm⟩).trans (le_of_eq ?_)
    rw [(conj_int E1_sq hL).2, setIntegral_const, volQ, one_smul, conj_sq]
  · rw [Cl_top]
    refine le_iInf fun J => le_iInf fun ν => le_iInf fun h => ?_
    set c := ∑ i, |e i| with hc
    let ψ : V → ℝ := fun x => 1 / 2 * dot e x + -c
    have hlin : ∀ x, HasFDerivAt ψ ((1 / 2 : ℝ) • ∑ i, e i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x := fun x => by
      have : ψ = fun x => ((1 / 2 : ℝ) • ∑ i, e i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x + -c := by funext x; simp [ψ, dot]
      rw [this]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _
    have hψ : Smooth ψ := by
      have : ψ = fun x => ((1 / 2 : ℝ) • ∑ i, e i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x + -c := by funext x; simp [ψ, dot]
      rw [this]; exact (ContinuousLinearMap.contDiff _).add contDiff_const
    have hgr : ∀ x, grad ψ x = (1 / 2 : ℝ) • e := fun x => by
      funext i; unfold grad; rw [(hlin x).fderiv]; simp [Pi.single_apply]
    have hb : ∀ x ∈ bdry, (1:ℝ) * ψ x ≤ 0 := fun x hx => by
      have : dot e x ≤ c := Finset.sum_le_sum fun i _ => by
        have h1 := (hx.1 i).1; have h2 := (hx.1 i).2
        calc e i * x i ≤ |e i| * x i := mul_le_mul_of_nonneg_right (le_abs_self _) h1
          _ ≤ |e i| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |e i| := mul_one _
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [ψ]; linarith
    have hw := weak_dual (lam := ⊤) E1_sq h.1 ⟨Or.inl rfl, by rw [h0]; simp⟩ (fun _ => h.2) hψ hb fun h => absurd rfl h
    unfold pc at hw; rw [if_pos rfl, add_zero] at hw
    refine le_trans (le_of_eq ?_) hw
    congr 1; unfold Jo; beta_reduce; rw [hf ψ hψ]; simp only [hgr, dot_smul, dot_self, sq_smul]
    rw [setIntegral_const, setIntegral_const, volQ, one_smul, one_smul]; ring

/-! ## Tile means -/
theorem avg_facts {ρ : Face → P2 → ℝ} (hρ : ∀ a, IntegrableOn (ρ a) sq01) (j : ℕ) :
    let r : Dy j → ℝ := fun P => 4 ^ j * ∫ p in tile P, ρ P.1 p
    tcInt r one = ∑ a, ∫ p in sq01, ρ a p ∧ tcL1 r ≤ ∑ a, ∫ p in sq01, |ρ a p| ∧ ((∀ a p, 0 ≤ ρ a p) → ∀ P, 0 ≤ r P) := by
  intro r
  have h4 : (0:ℝ) < 4 ^ j := by positivity
  have split : ∀ (g : P2 → ℝ) (a : Face), IntegrableOn g sq01 → ∑ k, ∫ p in tile ((a, k) : Dy j), g p = ∫ p in sq01, g p := fun g a hg => by
    rw [← tile_cover j a, integral_iUnion (fun k => meas_tile _) (fun k k' h => tile_disj h) (by rw [tile_cover]; exact hg), tsum_fintype]
  refine ⟨?_, ?_, fun h P => mul_nonneg h4.le (integral_nonneg fun p => h _ _)⟩
  · unfold tcInt; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← split _ a (hρ a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := tme_one ((a, k) : Dy j); unfold tme at this
    have e : tint one ((a, k) : Dy j) = (4 ^ j)⁻¹ := by field_simp; linarith
    rw [e]; simp only [r]; field_simp
  · unfold tcL1; rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← split _ a (hρ a).abs]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [r]; rw [abs_mul, abs_of_pos h4, mul_div_assoc, mul_div_cancel₀ _ h4.ne']
    exact abs_integral_le_integral_abs
#print axioms weak_dual
#print axioms Cl_const
#print axioms avg_facts
end FHE
