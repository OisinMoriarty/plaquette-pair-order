import BrTorus
/-! Audit bridge, part 2: ground spaces, averages, and `PairOrder`. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Bridge
open Matrix FH.A FH.AR
section gen
variable {M : Type} [Fintype M] [DecidableEq M]
/-- a subspace of the Euclidean space, seen as functions -/
def fn (S : Submodule ℂ (FixedHopping.Fock M)) : Submodule ℂ (Vec M) := S.comap (WithLp.linearEquiv 2 ℂ (Vec M)).symm.toLinearMap
theorem mem_fn {S : Submodule ℂ (FixedHopping.Fock M)} {v : Vec M} : v ∈ fn S ↔ (WithLp.toLp 2 v : FixedHopping.Fock M) ∈ S := Iff.rfl
theorem sand_eq (ψ φ : FixedHopping.Fock M) (A : Op M) : FixedHopping.sand ψ A φ = star (WithLp.ofLp ψ) ⬝ᵥ (A *ᵥ WithLp.ofLp φ) := by
  unfold FixedHopping.sand
  simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin_apply, mul_comm]
theorem nrm_of (ψ : FixedHopping.Fock M) : nrm (WithLp.ofLp ψ) = ‖ψ‖ := rfl

/-- the infimum over unit vectors is the lowest eigenvalue -/
theorem floor_eq {H : Op M} (hH : Hᴴ = H) {S : Submodule ℂ (FixedHopping.Fock M)} (hV : ∀ v ∈ fn S, H *ᵥ v ∈ fn S) {E : ℝ}
    (hE : Lowest H (fn S) E) : FixedHopping.floor H S = E := by
  obtain ⟨⟨w, ⟨hw, hwE⟩, hw0⟩, -⟩ := id hE
  obtain ⟨E', hE', hb⟩ := lowest_bound hH (fn S) hV ⟨w, hw, hw0⟩
  obtain rfl := hE.unique hE'
  have hn : nrm w ≠ 0 := fun h => hw0 (nrm_eq_zero h)
  unfold FixedHopping.floor
  refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 (((nrm w)⁻¹ : ℂ) • w), (fn S).smul_mem _ hw, ?_, ?_⟩, ?_⟩
  · rw [← nrm_of]; show nrm (((nrm w)⁻¹ : ℂ) • w) = 1
    rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg w), inv_mul_cancel₀ hn]
  · rw [sand_eq]; show E = (star (((nrm w)⁻¹ : ℂ) • w) ⬝ᵥ (H *ᵥ (((nrm w)⁻¹ : ℂ) • w))).re
    have h1 : (nrm (((nrm w)⁻¹ : ℂ) • w))^2 = 1 := by
      rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg w), inv_mul_cancel₀ hn, one_pow]
    rw [mulVec_smul, hwE, smul_comm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← nrm_sq, h1, mul_one]
  · rintro x ⟨ψ, hψ, h1, rfl⟩
    have := hb (WithLp.ofLp ψ) hψ
    rw [nrm_of, h1] at this; rw [sand_eq]; linarith
theorem ground_eq {H : Op M} {S : Submodule ℂ (FixedHopping.Fock M)} {E : ℝ} (hE : FixedHopping.floor H S = E) :
    fn (FixedHopping.groundSpace H S) = eig H (fn S) E := by
  ext v; rw [mem_fn]; unfold FixedHopping.groundSpace; rw [hE, Submodule.mem_inf]
  refine and_congr Iff.rfl ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply, Matrix.toEuclideanLin_apply]
  constructor
  · intro h; exact congrArg WithLp.ofLp h
  · intro h; exact congrArg (WithLp.toLp 2) h
/-- the chosen orthonormal basis of ROOT is an `ONB` of FH, and the averages agree -/
theorem mean_eq (G : Submodule ℂ (FixedHopping.Fock M)) : ∃ b : Fin (Module.finrank ℂ G) → Vec M, ONB (fn G) _ b ∧
    ∀ A : Op M, FixedHopping.meanOn G A = expect b A := by
  let B := stdOrthonormalBasis ℂ G
  refine ⟨fun i => WithLp.ofLp (B i : FixedHopping.Fock M), ⟨fun i j => ?_, le_antisymm ?_ fun v hv => ?_⟩, fun A => ?_⟩
  · have h := orthonormal_iff_ite.1 B.orthonormal i j
    rw [← h]; simp [PiLp.inner_apply, dotProduct, Submodule.coe_inner, mul_comm]
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (B i).2
  · have h := B.sum_repr ⟨_, hv⟩
    have h2 : v = ∑ i, B.repr ⟨_, hv⟩ i • WithLp.ofLp (B i : FixedHopping.Fock M) := by
      have h3 := congrArg (fun z : G => (WithLp.linearEquiv 2 ℂ (Vec M)) (z : FixedHopping.Fock M)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h3
      exact h3.symm
    rw [h2]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · unfold FixedHopping.meanOn expect; congr 1; exact Finset.sum_congr rfl fun i _ => sand_eq _ _ _
end gen

section torus
variable (L : ℕ) [NeZero L]
/-- for even sides the filling condition is the sector -/
theorem fill_eq (hL : Even L) : fn (FixedHopping.filling L) = sector (Tor L) (3*L^2/2) (3*L^2/2) := by
  obtain ⟨k, rfl⟩ := hL
  have e : 3*(k+k)^2 = 2*(3*(k+k)^2/2) := by
    have : 3*(k+k)^2 = 2*(6*k^2) := by ring
    omega
  ext v; rw [mem_fn]
  show (∀ S, ¬ (∀ s : Bool, 2 * cnt s S = 3*(k+k)^2) → v S = 0) ↔ ∀ S, v S ≠ 0 → cnt true S = _ ∧ cnt false S = _
  refine forall_congr' fun S => ?_
  have : (∀ s : Bool, 2 * cnt s S = 3*(k+k)^2) ↔ (cnt true S = 3*(k+k)^2/2 ∧ cnt false S = 3*(k+k)^2/2) := by
    rw [Bool.forall_bool]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  rw [← this]; tauto
/-- ROOT's average is the FH average over some ground basis -/
theorem rho_eq (hL : Even L) (r ε : ℝ) : ∃ n b, IsGround L r ε n b ∧ ∀ A : Op (Tor L × I1), FixedHopping.rho L r ε A = expect b A := by
  obtain ⟨n₀, b₀, -, E, hE, -⟩ := isGround_exists L r ε
  have hV : ∀ v ∈ fn (FixedHopping.filling L), Hel L r ε *ᵥ v ∈ fn (FixedHopping.filling L) := by
    rw [fill_eq L hL]; intro v hv T hT
    simp only [mulVec, dotProduct] at hT
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    have h1 := hv S (right_ne_zero_of_mul hS)
    have h2 := Hel_sh L r ε true T S (left_ne_zero_of_mul hS)
    have h3 := Hel_sh L r ε false T S (left_ne_zero_of_mul hS)
    exact ⟨by omega, by omega⟩
  have fl : FixedHopping.floor (Hel L r ε) (FixedHopping.filling L) = E := floor_eq (Hel_herm L r ε) hV (by rw [fill_eq L hL]; exact hE)
  obtain ⟨b, hb, h⟩ := mean_eq (FixedHopping.groundSpace (Hel L r ε) (FixedHopping.filling L))
  refine ⟨_, b, ⟨E, hE, ?_⟩, fun A => ?_⟩
  · rw [← fill_eq L hL, ← ground_eq fl]; exact hb
  · rw [← h A]; unfold FixedHopping.rho; rw [ham_eq]

theorem intensity_eq (hL : Even L) (r ε : ℝ) : ∃ n b, IsGround L r ε n b ∧
    FixedHopping.pairIntensity L r ε = (expect b ((∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x)).re / ((L:ℝ)^2)^2 ∧
    ∀ y : Tor L, FixedHopping.pairCorr L r ε 0 y = (expect b ((DD (lay1 L) 0)ᴴ * DD (lay1 L) y)).re := by
  obtain ⟨n, b, g, h⟩ := rho_eq L hL r ε
  refine ⟨n, b, g, ?_, fun y => ?_⟩
  · unfold FixedHopping.pairIntensity; simp only [pair_eq]; rw [← h, ← pow_mul]
  · unfold FixedHopping.pairCorr; simp only [pair_eq]; rw [← h]
end torus

/-- the conclusion of FH's Theorem 0.1 at `(r, ε)` gives ROOT's `PairOrder` -/
theorem order_of {r ε : ℝ} (h1 : ∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r ε n b →
    0.21 - η ≤ (expect b ((∑ x, DD (lay1 L) x)ᴴ * ∑ x, DD (lay1 L) x)).re / ((L:ℝ)^2)^2)
    (h2 : ∀ η > 0, ∃ L₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Even L → ∀ n b, IsGround L r ε n b →
    ∀ y : Tor L, 0.09 - η ≤ (expect b ((DD (lay1 L) 0)ᴴ * DD (lay1 L) y)).re) : FixedHopping.PairOrder r ε := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨L₀, h⟩ := h1 (21/100 - c) (by linarith)
    refine ⟨L₀, fun k hk => ?_⟩
    obtain ⟨n, b, g, e, -⟩ := intensity_eq (2*(k+1)) (even_two_mul _) r ε
    have := h (2*(k+1)) (by omega) (even_two_mul _) n b g
    rw [← e] at this; norm_num at this ⊢; linarith
  · obtain ⟨L₀, h⟩ := h2 (9/100 - c) (by linarith)
    refine ⟨L₀, fun k hk y => ?_⟩
    obtain ⟨n, b, g, -, e⟩ := intensity_eq (2*(k+1)) (even_two_mul _) r ε
    have := h (2*(k+1)) (by omega) (even_two_mul _) n b g y
    rw [← e] at this; norm_num at this ⊢; linarith
#print axioms order_of
end Bridge
