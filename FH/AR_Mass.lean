/-
FH.AR_Mass: the slab step of Lemma A.8 (the working text.md l. 383-385) on an actual linear system. `r` = decay rates of the
states, `W ≥ 0` = total weights of the letters, column sums `Σ_β W_{βα} ≤ r_α + c`. Then the total weight after time `τ`,
summed over final states, is at most `e^{cτ}`. Together with `event_expansion` this is a bound on the sum over all histories. 
-/
import FH.AR_Event
import FH.A_Hist

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open MeasureTheory Filter Topology NormedSpace Matrix
variable {K : Type} [Fintype K] [DecidableEq K]
section
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl

theorem isExp_eq {G E : Matrix K K ℂ} {t : ℝ} (hE : FH.A.IsExp ((t:ℂ) • G) E) (β α : K) : E β α = (NormedSpace.exp ℝ (t • G)) β α := by
  have h3 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • G)).mapL (ent β α)
  have h4 : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • ((t:ℂ) • G)^n) β α)) (E β α) :=
    Pi.hasSum.1 (Pi.hasSum.1 hE β) α
  refine h4.unique ?_
  convert h3 using 2 with n
  rw [expSeries_apply_eq, ent_apply]
  show _ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (((t:ℂ) • G)^n) β α
  simp

/-- there is a value of the series -/
theorem isExp_exists (G : Matrix K K ℂ) (t : ℝ) : ∃ E, FH.A.IsExp ((t:ℂ) • G) E := by
  refine ⟨NormedSpace.exp ℝ (t • G), ?_⟩
  refine Pi.hasSum.2 fun β => Pi.hasSum.2 fun α => ?_
  have h3 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • G)).mapL (ent β α)
  convert h3 using 2 with n
  rw [expSeries_apply_eq, ent_apply]
  show _ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (((t:ℂ) • G)^n) β α
  simp

theorem exp_entry_deriv (G : Matrix K K ℂ) (β α : K) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ℝ (t • G)) β α) (∑ γ, G β γ * (NormedSpace.exp ℝ (t • G)) γ α) t := by
  have h := (ent β α).hasFDerivAt.comp_hasDerivAt t (U_deriv' G t)
  have e : ent β α (G * U G t) = ∑ γ, G β γ * (NormedSpace.exp ℝ (t • G)) γ α := by
    rw [ent_apply, Matrix.mul_apply]; rfl
  rw [e] at h; exact h

/-- **The slab inequality of A.8.** -/
theorem mass_le (r : K → ℝ) (W : K → K → ℝ) (hW : ∀ β α, 0 ≤ W β α) {c τ : ℝ} (hτ : 0 ≤ τ) (hcol : ∀ α, ∑ β, W β α ≤ r α + c)
    {E : Matrix K K ℂ} (hE : FH.A.IsExp ((τ:ℂ) • (-(diagonal fun k => (r k : ℂ)) + Matrix.of fun β α => (W β α : ℂ))) E) (α : K) :
    ∑ β, (E β α).re ≤ Real.exp (c * τ) := by
  set G : Matrix K K ℂ := -(diagonal fun k => (r k : ℂ)) + Matrix.of fun β α => (W β α : ℂ) with hG
  set X : ℝ → Matrix K K ℂ := fun t => NormedSpace.exp ℝ (t • G)
  have hpos : ∀ t, 0 ≤ t → ∀ β α, 0 ≤ (X t β α).re := fun t ht β α => by
    obtain ⟨E', h'⟩ := isExp_exists G t
    have := (kernel_nonneg r (Matrix.of fun β α => (W β α : ℂ)) (fun i j => ⟨by simpa using hW i j, by simp⟩) ht h' β α).1
    rwa [isExp_eq h'] at this
  have hd : ∀ t, HasDerivAt (fun t => ∑ β, (X t β α).re) (∑ β, (∑ γ, G β γ * X t γ α).re) t := fun t => by
    have : HasDerivAt (fun t => ∑ β, Complex.reCLM (X t β α)) (∑ β, Complex.reCLM (∑ γ, G β γ * X t γ α)) t :=
      HasDerivAt.fun_sum fun β _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (exp_entry_deriv G β α t)
    exact this
  have hb : ∀ t ∈ Set.Icc 0 τ, (∑ β, (∑ γ, G β γ * X t γ α).re) ≤ c * ∑ β, (X t β α).re := fun t ht => by
    have e : ∀ β γ, (G β γ * X t γ α).re = (W β γ - if β = γ then r γ else 0) * (X t γ α).re := fun β γ => by
      have : G β γ = ((W β γ - if β = γ then r γ else 0 : ℝ) : ℂ) := by
        rw [hG]; by_cases h : β = γ
        · subst h; simp; ring
        · simp [h]
      rw [this, Complex.re_ofReal_mul]
    simp only [Complex.re_sum, e]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (hpos t ht.1 γ α)
    have := hcol γ; simp; linarith
  have h := FH.A.Hist.slab hτ hd hb
  have h0 : ∑ β, (X 0 β α).re = 1 := by
    have : X 0 = 1 := by simp [X]
    rw [this, Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; simp [Matrix.one_apply, hβ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∑ β, (E β α).re = ∑ β, (X τ β α).re := Finset.sum_congr rfl fun β _ => by rw [isExp_eq hE]
  rw [h1]; simpa [h0] using h
end

/-- the arithmetic of the total rate in one slab: decay `g/(2t)` per failed site; `D` letters at most `g/(2t)` per failed site by
(A21)(ii); `V` letters at most `cV = 𝖢₂ε^{1-21α}` per site of `Z_j`. So `mass_le` applies with `c = cV·|Z_j|`. -/
theorem slab_total (F : K → ℕ) (WD WV : K → K → ℝ) {q cV : ℝ} {m : ℕ} (h1 : ∀ β α, 0 ≤ WD β α) (h2 : ∀ β α, 0 ≤ WV β α)
    (hD : ∀ α, ∑ β, WD β α ≤ q * F α) (hV : ∀ α, ∑ β, WV β α ≤ cV * m) {τ : ℝ} (hτ : 0 ≤ τ) {E : Matrix K K ℂ}
    (hE : FH.A.IsExp ((τ:ℂ) • (-(diagonal fun k => ((q * F k : ℝ) : ℂ)) + Matrix.of fun β α => ((WD β α + WV β α : ℝ) : ℂ))) E) (α : K) :
    ∑ β, (E β α).re ≤ Real.exp (cV * m * τ) :=
  mass_le (fun k => q * F k) (fun β α => WD β α + WV β α) (fun β α => add_nonneg (h1 _ _) (h2 _ _)) hτ
    (fun α => by rw [Finset.sum_add_distrib]; exact add_le_add (hD α) (hV α)) hE α

/-- "the sum of absolute values of a column of a matrix of size `n` is at most `√n ‖B‖`" (l. 379) -/
theorem column_sum (B : Matrix K K ℂ) {c : ℝ} (hB : FH.A.OpLe B c) (α : K) : ∑ β, ‖B β α‖ ≤ Real.sqrt (Fintype.card K) * c := by
  have h1 := hB.2 (Pi.single α 1)
  have h2 : FH.A.nrm (Pi.single α (1:ℂ)) = 1 := by
    unfold FH.A.nrm; rw [EuclideanSpace.norm_eq, Finset.sum_eq_single α]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2, mul_one] at h1
  have h3 : FH.A.nrm (B *ᵥ Pi.single α 1) = Real.sqrt (∑ β, ‖B β α‖^2) := by
    unfold FH.A.nrm; rw [EuclideanSpace.norm_eq]; simp
  rw [h3] at h1
  have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : K => (1:ℝ)) (fun β => ‖B β α‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))

/-- so a letter on `m` sites has total outgoing weight at most `2^{10m}` times its norm: `4^m` inputs times `√(2^{16m})` -/
theorem outgoing (m : ℕ) : (4:ℝ)^m * Real.sqrt ((2:ℝ)^(16*m)) = 2^(10*m) := by
  rw [show (2:ℝ)^(16*m) = (2^(8*m))^2 by rw [← pow_mul]; ring_nf, Real.sqrt_sq (by positivity),
    show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; ring_nf

#print axioms mass_le
#print axioms slab_total
#print axioms column_sum
end FH.AR
