import FH.Final
import ROOT
/-! Audit bridge, part 1: the periodic array of the frozen ROOT is the periodic array of FH. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Bridge
open Matrix FH.A FH.AR
section herm
variable {M : Type} [Fintype M] [DecidableEq M]
theorem lowest_bound {H : Op M} (hH : Hᴴ = H) (V : Submodule ℂ (Vec M)) (hV : ∀ v ∈ V, H *ᵥ v ∈ V) (hne : ∃ v ∈ V, v ≠ 0) :
    ∃ E, Lowest H V E ∧ ∀ v ∈ V, E * (nrm v)^2 ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  set f : Vec M → ℝ := fun v => (star v ⬝ᵥ (H *ᵥ v)).re
  have hf : Continuous f := by
    simp only [f, dotProduct, mulVec]; fun_prop
  set K : Set (Vec M) := {v | v ∈ V ∧ nrm v = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (Submodule.closed_of_finiteDimensional V).inter (isClosed_eq nrm_cont continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Vec M)) (r := 1)).subset fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Finset M)) i
      exact this.trans (le_of_eq hv.2)
  obtain ⟨w, hw, hw0⟩ := hne
  have hwn : nrm w ≠ 0 := fun h => hw0 (nrm_eq_zero h)
  have hKn : K.Nonempty := ⟨((nrm w)⁻¹ : ℂ) • w, V.smul_mem _ hw, by
    rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg w), inv_mul_cancel₀ hwn]⟩
  obtain ⟨v0, hv0, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
  set m := f v0
  have hlow : ∀ v ∈ V, m * (nrm v)^2 ≤ f v := fun v hv => by
    by_cases h : nrm v = 0
    · rw [nrm_eq_zero h]; simp [f, nrm]
    · have h1 : ((nrm v)⁻¹ : ℂ) • v ∈ K := ⟨V.smul_mem _ hv, by
        rw [nrm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg v), inv_mul_cancel₀ h]⟩
      have h2 : m ≤ f (((nrm v)⁻¹ : ℂ) • v) := hmin h1
      have h3 : f (((nrm v)⁻¹ : ℂ) • v) = ((nrm v)⁻¹)^2 * f v := by
        simp only [f]; rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
        have : star ((nrm v : ℂ)⁻¹) = (((nrm v)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
        rw [this, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
      rw [h3] at h2
      have h4 : 0 < (nrm v)^2 := by positivity
      calc m * (nrm v)^2 ≤ ((nrm v)⁻¹)^2 * f v * (nrm v)^2 := by gcongr
        _ = f v := by field_simp
  -- the minimiser is an eigenvector
  set z := H *ᵥ v0 - (m:ℂ) • v0
  have hz : z ∈ V := V.sub_mem (hV _ hv0.1) (V.smul_mem _ hv0.1)
  have hsym : ∀ a b : Vec M, star a ⬝ᵥ (H *ᵥ b) = star (star b ⬝ᵥ (H *ᵥ a)) := fun a b => by
    rw [star_dotProduct, adj_dot, hH]
  have hz0 : z = 0 := by
    have hsq : ∀ t : ℝ, 0 ≤ 2*t*(nrm z)^2 + t^2 * (f z - m*(nrm z)^2) := fun t => by
      have h1 := hlow (v0 + (t:ℂ) • z) (V.add_mem hv0.1 (V.smul_mem _ hz))
      have e1 : (nrm (v0 + (t:ℂ) • z))^2 = 1 + 2*t*(star z ⬝ᵥ v0).re + t^2*(nrm z)^2 := by
        have h2 : (star v0 ⬝ᵥ z).re = (star z ⬝ᵥ v0).re := by
          rw [show star v0 ⬝ᵥ z = star (star z ⬝ᵥ v0) by rw [star_dotProduct]]; exact Complex.conj_re _
        have h3 : (star v0 ⬝ᵥ v0).re = 1 := by rw [← nrm_sq, hv0.2]; norm_num
        rw [nrm_sq, nrm_sq, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
        simp only [Complex.add_re, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, h2, h3]; ring
      have e2 : f (v0 + (t:ℂ) • z) = m + 2*t*(star z ⬝ᵥ (H *ᵥ v0)).re + t^2 * f z := by
        have h2 : (star v0 ⬝ᵥ (H *ᵥ z)).re = (star z ⬝ᵥ (H *ᵥ v0)).re := by rw [hsym]; exact Complex.conj_re _
        have h3 : (star v0 ⬝ᵥ (H *ᵥ v0)).re = m := rfl
        simp only [f]
        rw [mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
        simp only [Complex.add_re, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, h2, h3]; ring
      have e3 : (nrm z)^2 = (star z ⬝ᵥ (H *ᵥ v0)).re - m * (star z ⬝ᵥ v0).re := by
        rw [nrm_sq]; nth_rewrite 2 [show z = H *ᵥ v0 - (m:ℂ) • v0 from rfl]
        rw [dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
      rw [e1, e2] at h1
      have e4 : 2*t*(nrm z)^2 = 2*t*(star z ⬝ᵥ (H *ᵥ v0)).re - m*(2*t*(star z ⬝ᵥ v0).re) := by rw [e3]; ring
      rw [e4]; linarith
    by_contra hne
    have hp : 0 < (nrm z)^2 := by have : nrm z ≠ 0 := fun h => hne (nrm_eq_zero h); positivity
    set c := f z - m*(nrm z)^2
    have hc : 0 ≤ c := sub_nonneg.2 (hlow z hz)
    have h1 := hsq (-(nrm z)^2/(c + (nrm z)^2))
    have hd : 0 < c + (nrm z)^2 := by linarith
    have : 2*(-(nrm z)^2/(c + (nrm z)^2))*(nrm z)^2 + (-(nrm z)^2/(c + (nrm z)^2))^2 * c = -((nrm z)^2)^2 * (c + 2*(nrm z)^2) / (c + (nrm z)^2)^2 := by
      field_simp; ring
    rw [this] at h1
    have : -((nrm z)^2)^2 * (c + 2*(nrm z)^2) / (c + (nrm z)^2)^2 < 0 := div_neg_of_neg_of_pos (by nlinarith [sq_nonneg ((nrm z)^2), mul_pos (mul_pos hp hp) (by linarith : 0 < c + 2*(nrm z)^2)]) (by positivity)
    linarith
  refine ⟨m, ⟨⟨v0, ⟨hv0.1, sub_eq_zero.1 hz0⟩, ?_⟩, ?_⟩, hlow⟩
  · intro h; have := hv0.2; rw [h] at this; simp [nrm] at this
  · rintro E ⟨v, ⟨hv, hE⟩, hv'⟩
    have h1 := hlow v hv
    have h2 : f v = E * (nrm v)^2 := by simp only [f]; rw [hE, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, nrm_sq]
    have h3 : 0 < (nrm v)^2 := by have : nrm v ≠ 0 := fun h => hv' (nrm_eq_zero h); positivity
    rw [h2] at h1; exact le_of_mul_le_mul_right h1 h3

end herm
section dict
variable (L : ℕ) [NeZero L]
theorem idx_lt (a b : FixedHopping.Mode (FixedHopping.Torus L)) :
    FixedHopping.idxT L a < FixedHopping.idxT L b ↔ (lay1 L).rk a < (lay1 L).rk b := by
  obtain ⟨⟨a1,a2⟩,a3,a4⟩ := a; obtain ⟨⟨b1,b2⟩,b3,b4⟩ := b
  have ha : a3.val < 4 := ZMod.val_lt a3
  have hb : b3.val < 4 := ZMod.val_lt b3
  have ea : (show Fin 4 from a3).val = a3.val := rfl
  have eb : (show Fin 4 from b3).val = b3.val := rfl
  show ((a1.val*L+a2.val)*4+a3.val)*2+(if a4 then 0 else 1) < ((b1.val*L+b2.val)*4+b3.val)*2+(if b4 then 0 else 1) ↔
    16*(a1.val*L+a2.val)+(2*a3.val+if a4 then 0 else 1) < 16*(b1.val*L+b2.val)+(2*b3.val+if b4 then 0 else 1)
  generalize a1.val*L+a2.val = p; generalize b1.val*L+b2.val = q
  cases a4 <;> cases b4 <;> simp <;> omega
theorem ann_eq (m : FixedHopping.Mode (FixedHopping.Torus L)) :
    (FixedHopping.ann (FixedHopping.idxT L) m : Matrix _ _ ℂ) = ann (lay1 L).rk m := by
  ext A B; unfold FixedHopping.ann ann before
  simp only [idx_lt]; rfl
theorem cre_eq (m : FixedHopping.Mode (FixedHopping.Torus L)) :
    (FixedHopping.cre (FixedHopping.idxT L) m : Matrix _ _ ℂ) = (ann (lay1 L).rk m)ᴴ := by
  unfold FixedHopping.cre; rw [ann_eq]
theorem plaq_eq (x : Tor L) : (FixedHopping.plaquette (FixedHopping.idxT L) x : Matrix _ _ ℂ) = hraw (lay1 L) x := by
  unfold FixedHopping.plaquette FixedHopping.num hraw nn cc
  simp only [ann_eq, cre_eq]; rfl
theorem link_eq (r : ℝ) (x y : Tor L) : (FixedHopping.linkHop (FixedHopping.idxT L) r x y : Matrix _ _ ℂ) = WW (lay1 L) r x y := by
  have e : WW (lay1 L) r x y = - ∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Bool, ((TT r i j : ℝ) : ℂ) • ((cc (lay1 L) x i s)ᴴ * cc (lay1 L) y j s + (cc (lay1 L) y j s)ᴴ * cc (lay1 L) x i s) := by
    unfold WW; rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e]; unfold FixedHopping.linkHop cc; simp only [ann_eq, cre_eq]; rfl
theorem ham_eq (r ε : ℝ) : (FixedHopping.hamiltonian L r ε : Matrix _ _ ℂ) = Hel L r ε := by
  unfold FixedHopping.hamiltonian Hel; simp only [plaq_eq, link_eq, Fintype.sum_bool]; rfl
theorem pair_eq (x : Tor L) : (FixedHopping.pairOp (FixedHopping.idxT L) x : Matrix _ _ ℂ) = DD (lay1 L) x := by
  have c : ∀ j : Fin 4, (((j:ℕ) : ZMod 4)) = (j : Fin 4) := by decide
  unfold FixedHopping.pairOp DD cc; simp only [ann_eq, c]; rfl
end dict
end Bridge
