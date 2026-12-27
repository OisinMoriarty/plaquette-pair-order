import FH.D84G_Family
import FH.D84P_Exact
import FH.HX_XK

/-! In the exact thermal response one may bound the zero-probe ratio by
two after raising the size threshold. The microscopic coefficient then
need not see the error coefficient in H.7. -/
open Matrix FH.HI
noncomputable section
namespace FH.HR.D84G

variable {D : Local} {p : Pt} {Zper η : Pt → ℝ} {μs c Cβ : ℝ}

/-- The normalizing ratio for the exact doubled heat trace. -/
def ratio (D : Local) (Zper : Pt → ℝ) (p : Pt) : ℝ :=
  pf p.β (two (Hmu D p.L p.ε p.μ)) / Zper p

theorem ratio_eq (D : Local) (Zper : Pt → ℝ) (p : Pt) :
    ratio D Zper p = pf p.β (Hmu D p.L p.ε p.μ) ^ 2 / Zper p := by
  rw [ratio, FH.HX.Pe.pf_two (Hmu_herm D p.L p.ε p.μ)]

/-- The threshold for the numerical part of the H.7 error. -/
theorem residual_unit {L : ℕ} [NeZero L] {H r : ℝ}
    (hL : ⌈H⌉₊ ≤ L) (hr : 0 ≤ r) (hu : r ≤ (Nn L ^ 40)⁻¹) : H * r ≤ 1 := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hn : 1 ≤ Nn L := one_le_pow₀ hl
  have hn' : 0 < Nn L := zero_lt_one.trans_le hn
  have h₁ : (L:ℝ) ≤ Nn L := by
    rw [Nn, pow_two]
    exact le_mul_of_one_le_right (by positivity) hl
  have h₂ : Nn L ≤ Nn L ^ 40 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ hn (by norm_num))
  have h : H ≤ Nn L ^ 40 := (Nat.ceil_le.mp hL).trans (h₁.trans h₂)
  exact (mul_le_mul h hu hr (pow_nonneg hn'.le _)).trans_eq (mul_inv_cancel₀ (by positivity))

/-- H.7 pays its ratio error by a single additional L threshold, uniform
in ε. No assumption about the probed derivatives enters this step. -/
theorem ratio_domain (h : H_7 D Zper η μs c Cβ) :
    OnDomain D μs c Cβ (fun p => 0 < Zper p ∧ 0 < ratio D Zper p ∧ |ratio D Zper p-1| ≤ 1) := by
  obtain ⟨H, r, e, l, he, h7⟩ := h
  refine ⟨r, e, fun R => max (l R) ⌈H⌉₊, he, ?_⟩
  rintro p ⟨hr, hε, hε', hev, h₄, hl, ht⟩
  obtain ⟨hl', hH⟩ := max_le_iff.mp hl
  obtain ⟨hη, hu, hz, herr⟩ := h7 p ⟨hr, hε, hε', hev, h₄, hl', ht⟩
  refine ⟨hz, div_pos (pf_pos (two_herm (Hmu_herm _ _ _ _)) _) hz, ?_⟩
  rw [ratio_eq]
  exact herr.trans (residual_unit hH hη hu)

/-- The allowed temperature condition contains at least one whole cell. -/
theorem time_cell {L : ℕ} [NeZero L] {τ β : ℝ}
    (hτ : 0 < τ) (h : Allowed τ L β) : 0 < β ∧ τ ≤ β := by
  obtain ⟨k, hk, rfl⟩ := h
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 1 ≤ 2 * (L:ℝ) * k :=
    one_le_mul_of_one_le_of_one_le (by linarith) hk'
  exact ⟨mul_pos hτ (zero_lt_one.trans_le ht), le_mul_of_one_le_right hτ.le ht⟩

#print axioms ratio_eq
#print axioms residual_unit
#print axioms ratio_domain
#print axioms time_cell

end FH.HR.D84G
