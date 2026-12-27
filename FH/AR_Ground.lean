/-
FH.AR_Ground: tests of `Theorem_0_1` (FH.A_Model). 
1. `IsGround` can be satisfied: for every even `L ≥ 1`, every `r, ε`, the lowest eigenvalue of the concrete Hamiltonian at filling 3N/2 + 3N/2
   exists and its eigenspace has an orthonormal basis with `n ≥ 1` vectors. So the statement is not vacuous.
2. The expectation does not depend on the basis chosen in `IsGround`.
-/
import FH.AR_Rot
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open Matrix FH.A

/-! ## Hermitian matrices on an invariant subspace -/
section herm
variable {M : Type} [Fintype M] [DecidableEq M]

theorem nrm_eq_zero {v : Vec M} (h : nrm v = 0) : v = 0 := by
  unfold nrm at h; rw [norm_eq_zero] at h
  funext i; exact congrFun (congrArg WithLp.ofLp h) i
theorem nrm_smul (c : ℂ) (v : Vec M) : nrm (c • v) = ‖c‖ * nrm v := by unfold nrm; rw [WithLp.toLp_smul, norm_smul]
theorem nrm_cont : Continuous (nrm : Vec M → ℝ) := by
  unfold nrm; exact continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem lowest_exists {H : Op M} (hH : Hᴴ = H) (V : Submodule ℂ (Vec M)) (hV : ∀ v ∈ V, H *ᵥ v ∈ V) (hne : ∃ v ∈ V, v ≠ 0) :
    ∃ E, Lowest H V E := by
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
  refine ⟨m, ⟨v0, ⟨hv0.1, sub_eq_zero.1 hz0⟩, ?_⟩, ?_⟩
  · intro h; have := hv0.2; rw [h] at this; simp [nrm] at this
  · rintro E ⟨v, ⟨hv, hE⟩, hv'⟩
    have h1 := hlow v hv
    have h2 : f v = E * (nrm v)^2 := by simp only [f]; rw [hE, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, nrm_sq]
    have h3 : 0 < (nrm v)^2 := by have : nrm v ≠ 0 := fun h => hv' (nrm_eq_zero h); positivity
    rw [h2] at h1; exact le_of_mul_le_mul_right h1 h3

/-- every subspace has an orthonormal basis in the sense of `ONB` -/
theorem onb_exists (G : Submodule ℂ (Vec M)) : ∃ n b, ONB G n b := by
  let e := (WithLp.linearEquiv 2 ℂ (Vec M))
  let G' : Submodule ℂ (EuclideanSpace ℂ (Finset M)) := G.comap e.toLinearMap
  let B := stdOrthonormalBasis ℂ G'
  refine ⟨_, fun i => WithLp.ofLp (B i : EuclideanSpace ℂ (Finset M)), ?_, ?_⟩
  · intro i j
    have h := orthonormal_iff_ite.1 B.orthonormal i j
    rw [← h]; simp [PiLp.inner_apply, dotProduct, Submodule.coe_inner, mul_comm]
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (B i).2
    · intro v hv
      have hv' : WithLp.toLp 2 v ∈ G' := hv
      have h := B.sum_repr ⟨_, hv'⟩
      have h2 : v = ∑ i, B.repr ⟨_, hv'⟩ i • WithLp.ofLp (B i : EuclideanSpace ℂ (Finset M)) := by
        have h3 := congrArg (fun z : G' => e (z : EuclideanSpace ℂ (Finset M))) h
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- the expectation does not depend on the orthonormal basis: `Σ_i ⟨b_i, A b_i⟩ = Σ_j ⟨b'_j, A b'_j⟩` -/
theorem expect_indep {G : Submodule ℂ (Vec M)} {n n' : ℕ} {b : Fin n → Vec M} {b' : Fin n' → Vec M} (h : ONB G n b) (h' : ONB G n' b') (A : Op M) :
    ∑ i, star (b i) ⬝ᵥ (A *ᵥ b i) = ∑ j, star (b' j) ⬝ᵥ (A *ᵥ b' j) := by
  have ex : ∀ {n n'} {b : Fin n → Vec M} {b' : Fin n' → Vec M}, ONB G n b → ONB G n' b' → ∀ i, b i = ∑ j, (star (b' j) ⬝ᵥ b i) • b' j := by
    intro n n' b b' h h' i
    have hm : b i ∈ Submodule.span ℂ (Set.range b') := by rw [h'.span, ← h.span]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
    have : ∀ j, star (b' j) ⬝ᵥ b i = c j := fun j => by
      rw [← hc, dotProduct_sum, Finset.sum_eq_single j]
      · rw [dotProduct_smul, h'.ortho, if_pos rfl]; simp
      · intro k _ hk; rw [dotProduct_smul, h'.ortho, if_neg (Ne.symm hk)]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this]; exact hc.symm
  have cj : ∀ v w : Vec M, star v ⬝ᵥ w = star (star w ⬝ᵥ v) := fun v w => by rw [star_dotProduct]
  calc _ = ∑ i, ∑ j, (star (b' j) ⬝ᵥ b i) * (star (b i) ⬝ᵥ (A *ᵥ b' j)) := Finset.sum_congr rfl fun i _ => by
        nth_rewrite 2 [ex h h' i]; rw [mulVec_sum, dotProduct_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    _ = ∑ j, ∑ i, (star (b' j) ⬝ᵥ b i) * (star (b i) ⬝ᵥ (A *ᵥ b' j)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => by
        have e := congrArg star (ex h' h j); rw [star_sum] at e
        conv_rhs => rw [e, sum_dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [star_smul, smul_dotProduct, smul_eq_mul, ← cj]
end herm

/-! ## Charge conservation of the concrete Hamiltonian -/
section charge
variable {P : Type} [Fintype P] [DecidableEq P]
/-- `A` changes the number of electrons of spin `s` by `k` -/
def Sh (s : Bool) (k : ℤ) (A : Op (P × I1)) : Prop := ∀ T S, A T S ≠ 0 → (cnt s T : ℤ) = cnt s S + k
theorem Sh.mul {s : Bool} {k k' : ℤ} {A B : Op (P × I1)} (hA : Sh s k A) (hB : Sh s k' B) : Sh s (k + k') (A * B) := fun T S h => by
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA T U (left_ne_zero_of_mul hU), hB U S (right_ne_zero_of_mul hU)]; ring
theorem Sh.add {s : Bool} {k : ℤ} {A B : Op (P × I1)} (hA : Sh s k A) (hB : Sh s k B) : Sh s k (A + B) := fun T S h => by
  by_cases h1 : A T S = 0
  · exact hB T S (by intro h2; apply h; simp [h1, h2])
  · exact hA T S h1
theorem Sh.neg {s : Bool} {k : ℤ} {A : Op (P × I1)} (hA : Sh s k A) : Sh s k (-A) := fun T S h => hA T S (by simpa using h)
theorem Sh.smul {s : Bool} {k : ℤ} {A : Op (P × I1)} (c : ℂ) (hA : Sh s k A) : Sh s k (c • A) := fun T S h => hA T S (by intro h1; apply h; simp [h1])
theorem Sh.sum {ι : Type*} {s : Bool} {k : ℤ} {A : ι → Op (P × I1)} (F : Finset ι) (h : ∀ i ∈ F, Sh s k (A i)) : Sh s k (∑ i ∈ F, A i) := fun T S hT => by
  rw [Matrix.sum_apply] at hT
  obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT; exact h i hi T S h1
theorem ann_sh (rk : P × I1 → ℕ) (m : P × I1) (s : Bool) : Sh s (if m.2.2 = s then -1 else 0) (ann rk m) := fun T S h => by
  unfold ann at h
  have h1 : m ∈ S ∧ T = S.erase m := by by_contra hc; rw [if_neg hc] at h; exact h rfl
  obtain ⟨h1, rfl⟩ := h1
  unfold cnt; rw [Finset.filter_erase]
  split_ifs with hs
  · have hm : m ∈ S.filter fun m => m.2.2 = s := Finset.mem_filter.2 ⟨h1, hs⟩
    rw [← Finset.card_erase_add_one hm]; push_cast; ring
  · rw [Finset.erase_eq_of_notMem (by simp [hs])]; simp
theorem cre_sh (rk : P × I1 → ℕ) (m : P × I1) (s : Bool) : Sh s (if m.2.2 = s then 1 else 0) (ann rk m)ᴴ := fun T S h => by
  have := ann_sh rk m s S T (by rw [conjTranspose_apply] at h; exact fun h1 => h (by rw [h1, star_zero]))
  rw [this]; split_ifs <;> ring
theorem hop_sh (rk : P × I1 → ℕ) (m m' : P × I1) (hs : m.2.2 = m'.2.2) (s : Bool) : Sh s 0 ((ann rk m)ᴴ * ann rk m') := by
  have := (cre_sh rk m s).mul (ann_sh rk m' s); rw [hs] at this
  convert this using 1; split_ifs <;> ring
variable {l : Lay P I1} (hl : l.emb = id)
include hl
theorem hraw_sh (x : P) (s : Bool) : Sh s 0 (hraw l x) := by
  have h : ∀ i j s', Sh s 0 ((cc l x i s')ᴴ * cc l x j s') := fun i j s' => hop_sh _ _ _ (by simp [hl]) s
  unfold hraw
  refine (Sh.sum _ fun j _ => Sh.sum _ fun s' _ => (h _ _ _).add (h _ _ _)).neg.add (Sh.smul _ (Sh.sum _ fun j _ => ?_))
  have := (h j j true).mul (h j j false); rwa [add_zero] at this
theorem WW_sh (r : ℝ) (x y : P) (s : Bool) : Sh s 0 (WW l r x y) := by
  unfold WW
  exact (Sh.sum _ fun s' _ => Sh.sum _ fun i _ => Sh.sum _ fun j _ => Sh.smul _
    ((hop_sh _ _ _ (by simp [hl]) s).add (hop_sh _ _ _ (by simp [hl]) s))).neg
omit hl
theorem hraw_herm (l : Lay P I1) (x : P) : (hraw l x)ᴴ = hraw l x := by
  have hn : ∀ j s, (nn l x j s)ᴴ = nn l x j s := fun j s => by unfold nn; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hq : ∀ j, (nn l x j true * nn l x j false)ᴴ = nn l x j true * nn l x j false := fun j => by
    rw [conjTranspose_mul, hn, hn]
    -- `n_↑ n_↓ = n_↓ n_↑`: both are diagonal
    have dg : ∀ s, nn l x j s = diagonal fun S => if (x, l.emb (j, s)) ∈ S then (1:ℂ) else 0 := fun s => by
      ext T S; unfold nn cc
      have := cre_mul_apply l.rk (x, l.emb (j,s)) (ann l.rk (x, l.emb (j,s))) T S
      unfold cre at this; rw [this, diagonal_apply]
      by_cases h : (x, l.emb (j, s)) ∈ T
      · rw [if_pos h]; unfold ann
        by_cases e : T = S
        · subst e; rw [if_pos ⟨h, rfl⟩, if_pos rfl, if_pos h, before_erase h]; simp [← mul_pow]
        · rw [if_neg, mul_zero, if_neg e]; rintro ⟨h1, h2⟩; exact e (by rw [← Finset.insert_erase h, h2, Finset.insert_erase h1])
      · rw [if_neg h]; by_cases e : T = S
        · rw [if_pos e, if_neg h]
        · rw [if_neg e]
    rw [dg, dg, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext S; ring
  unfold hraw
  rw [conjTranspose_add, conjTranspose_neg, conjTranspose_smul, conjTranspose_sum, conjTranspose_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  · simp only [hq]; congr 1; simp
theorem WW_herm (l : Lay P I1) (r : ℝ) (x y : P) : (WW l r x y)ᴴ = WW l r x y := by
  unfold WW; rw [conjTranspose_neg, conjTranspose_sum]; congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [conjTranspose_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  congr 1; exact Complex.conj_ofReal _
end charge

theorem Hel_herm (L : ℕ) [NeZero L] (r ε : ℝ) : (Hel L r ε)ᴴ = Hel L r ε := by
  unfold Hel
  rw [conjTranspose_add, conjTranspose_sum, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => hraw_herm _ x
  · congr 1
    · exact Complex.conj_ofReal _
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun b _ => WW_herm _ _ _ _
theorem Hel_sh (L : ℕ) [NeZero L] (r ε : ℝ) (s : Bool) : Sh s 0 (Hel L r ε) := by
  unfold Hel
  exact (Sh.sum _ fun x _ => hraw_sh rfl x s).add (Sh.smul _ (Sh.sum _ fun x _ => Sh.sum _ fun b _ => WW_sh rfl _ _ _ s))

/-- **Non-vacuity of Theorem 0.1**: the ground space of every size exists and is nonzero. -/
theorem isGround_exists (L : ℕ) [NeZero L] (r ε : ℝ) : ∃ n b, 1 ≤ n ∧ IsGround L r ε n b := by
  classical
  set u := 3*L^2/2
  have hu : u ≤ 4 * L^2 := by omega
  have hV : ∀ v ∈ sector (Tor L) u u, Hel L r ε *ᵥ v ∈ sector (Tor L) u u := fun v hv T hT => by
    simp only [mulVec, dotProduct] at hT
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    have h1 := hv S (right_ne_zero_of_mul hS)
    have h2 := Hel_sh L r ε true T S (left_ne_zero_of_mul hS)
    have h3 := Hel_sh L r ε false T S (left_ne_zero_of_mul hS)
    exact ⟨by omega, by omega⟩
  have hne : ∃ v ∈ sector (Tor L) u u, v ≠ 0 := by
    have hc : Fintype.card (Tor L × Fin 4) = 4 * L^2 := by simp [ZMod.card]; ring
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Tor L × Fin 4))) (n := u) (by rw [Finset.card_univ, hc]; exact hu)
    let S : Finset (Tor L × I1) := Finset.univ.filter fun m => (m.1, m.2.1) ∈ A
    have hS : ∀ s, cnt s S = u := fun s => by
      rw [← hA]; unfold cnt
      refine Finset.card_bij (fun m _ => (m.1, m.2.1)) (fun m hm => ?_) (fun a ha b hb h => ?_) fun p hp => ?_
      · simpa [S] using (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).2
      · have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2 (h1.trans h2.symm))
      · exact ⟨(p.1, p.2, s), by simp [S, hp], rfl⟩
    refine ⟨Pi.single S 1, fun T hT => ?_, fun h => ?_⟩
    · have : T = S := by by_contra hc; exact hT (Pi.single_eq_of_ne hc _)
      rw [this]; exact ⟨hS _, hS _⟩
    · have := congrFun h S; simp at this
  obtain ⟨E, hE⟩ := lowest_exists (Hel_herm L r ε) _ hV hne
  obtain ⟨n, b, hb⟩ := onb_exists (eig (Hel L r ε) (sector (Tor L) u u) E)
  refine ⟨n, b, ?_, E, hE, hb⟩
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  obtain ⟨⟨v, hv, hv0⟩, -⟩ := hE
  rw [← hb.span] at hv
  simp at hv; exact hv0 hv

/-- the value in `Theorem_0_1` does not depend on the basis: two choices have the same dimension-free sum -/
theorem ground_value_indep (L : ℕ) [NeZero L] (r ε : ℝ) {n n' : ℕ} {b b'} (h : IsGround L r ε n b) (h' : IsGround L r ε n' b') (A : Op (Tor L × I1)) :
    ∑ i, star (b i) ⬝ᵥ (A *ᵥ b i) = ∑ j, star (b' j) ⬝ᵥ (A *ᵥ b' j) := by
  obtain ⟨E, hE, hb⟩ := h; obtain ⟨E', hE', hb'⟩ := h'
  have : E = E' := hE.unique hE'
  subst this; exact expect_indep hb hb' A

#print axioms lowest_exists
#print axioms isGround_exists
#print axioms ground_value_indep
end FH.AR
