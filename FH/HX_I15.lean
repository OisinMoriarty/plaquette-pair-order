/-
FH.HX_I15: **Lemma I.15** proved: `I_15_proof : I_15`.
Route: the text's five steps, with an ultrafilter limit (FH.HX_GNS), smeared orbits in place of the Friedrichs extension (FH.HX_Abs), and `4/(ℓ|p|)` in
place of `π/(ℓ|p|)` in step 6.
-/
import FH.HX_Far
import FH.HX_Walk
import FH.HX_Scal

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## distances -/
section Dist
variable {L : ℕ} [NeZero L]
def cz (m n : ℤ) : Site L := ((m : ZMod L), (n : ZMod L))
lemma rep_min (m : ℤ) : (rep L (m : ZMod L)).natAbs ≤ m.natAbs := by
  have h1 := rep_bd (m : ZMod L)
  have h2 : ((rep L (m : ZMod L) : ℤ) : ZMod L) = (m : ZMod L) := rep_cast _
  have h3 : (L:ℤ) ∣ rep L (m : ZMod L) - m := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2.symm
  have h4 : 2 * |rep L (m : ZMod L)| ≤ (L:ℤ) := by exact_mod_cast h1
  obtain ⟨c, hc⟩ := h3
  generalize rep L (m : ZMod L) = r at *
  have L0 : (0:ℤ) < L := by have := NeZero.pos L; exact_mod_cast this
  by_contra hlt; push_neg at hlt
  have a1 : |m| < |r| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hlt
  have c0 : c = 0 := by
    have : |(L:ℤ) * c| < L := by rw [← hc]; have := abs_sub r m; omega
    rw [abs_mul, abs_of_pos L0] at this
    have h5 : |c| < 1 := by by_contra hh; push_neg at hh; nlinarith
    exact Int.abs_lt_one_iff.mp h5
  rw [c0, mul_zero] at hc; have : r = m := by linarith
  rw [this] at a1; exact lt_irrefl _ a1
lemma dinf_cz (m n : ℤ) : dinf (cz m n : Site L) ≤ max m.natAbs n.natAbs := max_le_max (rep_min m) (rep_min n)
/-- points of a ball differ from the centre by a small integer vector -/
lemma Bl_near (c : Site L) (R : ℕ) : ∀ x ∈ Bl c R, ∃ m n : ℤ, m.natAbs ≤ R ∧ n.natAbs ≤ R ∧ x = c + cz m n := by
  induction R with
  | zero => intro x hx; simp only [Bl, Finset.mem_singleton] at hx; exact ⟨0, 0, by simp, by simp, by rw [hx]; simp [cz]⟩
  | succ R ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨m, n, h1, h2, h3⟩ := ih x hx; exact ⟨m, n, by omega, by omega, h3⟩
    · obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
      simp only [eX', Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp he
      obtain ⟨m, n, h1, h2, h3⟩ := ih z hz'
      have key : x = z ∨ x = z + e1 L e.2 ∨ x = z - e1 L e.2 := by
        simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, Link.fst, Link.snd] at hx hz
        rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz] <;> simp
      have e1z : ∀ j, e1 L j = cz (if j then 0 else 1) (if j then 1 else 0) := fun j => by cases j <;> simp [e1, cz]
      have ca : ∀ m n m' n' : ℤ, (cz m n : Site L) + cz m' n' = cz (m+m') (n+n') := fun m n m' n' => by unfold cz; push_cast; rfl
      have cs : ∀ m n m' n' : ℤ, (cz m n : Site L) - cz m' n' = cz (m-m') (n-n') := fun m n m' n' => by unfold cz; push_cast; rfl
      rcases key with h | h | h
      · exact ⟨m, n, by omega, by omega, h.trans h3⟩
      · refine ⟨_, _, ?_, ?_, by rw [h, h3, add_assoc, e1z, ca]⟩ <;> cases e.2 <;> simp <;> omega
      · refine ⟨_, _, ?_, ?_, by rw [h, h3, add_sub_assoc, e1z, cs]⟩ <;> cases e.2 <;> simp <;> omega
lemma far_of {y : Site L} {m n : ℤ} {R : ℕ} (h : max m.natAbs n.natAbs + R < dinf y) : (cz m n : Site L) ∉ Bl y R := fun hx => by
  obtain ⟨m', n', h1, h2, h3⟩ := Bl_near y R _ hx
  have : y = cz (m - m') (n - n') := by
    have : y = cz m n - cz m' n' := by rw [h3]; simp
    rw [this]; unfold cz; push_cast; rfl
  have d := dinf_cz (L := L) (m - m') (n - n'); rw [← this] at d
  have : max (m - m').natAbs (n - n').natAbs ≤ max m.natAbs n.natAbs + R := by omega
  omega
end Dist

/-! ## Fourier -/
section Fou
variable {L : ℕ} [NeZero L] {σ : SOp L}
/-- `I(p)` -/
def Ip (σ : SOp L) (p : Site L) : ℝ := (ex σ ((bp (bS L) p)ᴴ * bp (bS L) p)).re
lemma Ip_nn (h : IsState σ) (p : Site L) : 0 ≤ Ip σ p := ex_sq_nn h _
lemma Ip_c (h : IsState σ) (p : Site L) : ex σ ((bp (bS L) p)ᴴ * bp (bS L) p) = (Ip σ p : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact ex_real h.herm (by unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose]))
/-- `σ(b_x†b_y) = ∑_p I(p)e^{ip(y-x)}` -/
theorem four (h : IsState σ) (hT : TransInv σ) (x y : Site L) : ex σ ((bS L x)ᴴ * bS L y) = ∑ p, (Ip σ p : ℂ) * chi p (y - x) := by
  have tr : ∀ x y : Site L, ex σ ((bS L x)ᴴ * bS L y) = ex σ ((bS L 0)ᴴ * bS L (y - x)) := fun x y => by unfold bS; rw [emb_star', emb_star']; exact ex_tr0 hT x y _ _
  have e : ∀ p, (Ip σ p : ℂ) = ((Nn L : ℂ)⁻¹)^2 * ∑ x', ∑ y', chi p (x' - y') * ex σ ((bS L 0)ᴴ * bS L (y' - x')) := fun p => by
    rw [← Ip_c h]; unfold bp
    rw [conjTranspose_smul, conjTranspose_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ex_smul', Finset.sum_mul, ex_sum']
    congr 1
    · rw [_root_.sq]; congr 1; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum, ex_sum']; refine Finset.sum_congr rfl fun y' _ => ?_
      rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ex_smul', tr x' y', sub_eq_add_neg x' y', chi_add, ← chi_conj]; congr 2
      rw [Complex.star_def, Complex.conj_conj]
  rw [tr x y]
  simp only [e, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have s : ∀ x' : Site L, ∑ p : Site L, ∑ y' : Site L, ((Nn L : ℂ)⁻¹)^2 * (chi p (x' - y') * ex σ ((bS L 0)ᴴ * bS L (y' - x'))) * chi p (y - x) = (Nn L : ℂ)⁻¹ * ex σ ((bS L 0)ᴴ * bS L (y - x)) := fun x' => by
    rw [Finset.sum_comm, Finset.sum_eq_single (x' + (y - x))]
    · have : ∀ p : Site L, ((Nn L : ℂ)⁻¹)^2 * (chi p (x' - (x' + (y - x))) * ex σ ((bS L 0)ᴴ * bS L (x' + (y - x) - x'))) * chi p (y - x) = ((Nn L : ℂ)⁻¹)^2 * ex σ ((bS L 0)ᴴ * bS L (y - x)) := fun p => by
        have c := chi_unit p (y - x)
        rw [show x' - (x' + (y - x)) = -(y - x) by abel, add_sub_cancel_left, ← chi_conj]; linear_combination (((Nn L : ℂ)⁻¹)^2 * ex σ ((bS L 0)ᴴ * bS L (y - x))) * c
      rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_site]
      have := NnC (L := L); field_simp
    · intro y' _ hy
      have : ∀ p : Site L, ((Nn L : ℂ)⁻¹)^2 * (chi p (x' - y') * ex σ ((bS L 0)ᴴ * bS L (y' - x'))) * chi p (y - x) = ((Nn L : ℂ)⁻¹)^2 * ex σ ((bS L 0)ᴴ * bS L (y' - x')) * chi p (x' - y' + (y - x)) := fun p => by rw [chi_add]; ring
      rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, chi_sum_q, if_neg, mul_zero]
      intro h0; exact hy (by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; abel)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x' _ => s x', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_site]
  have := NnC (L := L); field_simp
lemma Ip_sum (h : IsState σ) (hT : TransInv σ) : ∑ p, Ip σ p ≤ 1 := by
  have := four h hT 0 0
  simp only [sub_self, chi_zero, mul_one] at this
  rw [← Complex.ofReal_sum] at this
  have h2 := congrArg Complex.re this; rw [Complex.ofReal_re] at h2; rw [← h2]
  exact (ex_le h _).trans (pow_le_one₀ (opN_nonneg _) (bS_le _))
lemma chi_e1 (q : Site L) (j : Bool) : ‖chi q (e1 L j)‖ = 1 := by
  have := chi_unit q (e1 L j); have h2 : ‖chi q (e1 L j)‖^2 = 1 := by
    rw [mul_comm, Complex.mul_conj] at this; rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast this
  nlinarith [norm_nonneg (chi q (e1 L j))]
/-- geometric mean -/
lemma geo (q : Site L) (j : Bool) {l : ℕ} (hl : 0 < l) : ‖(l:ℂ)⁻¹ * ∑ a ∈ Finset.range l, chi q (e1 L j)^a‖ ≤ 1 ∧ ‖(l:ℂ)⁻¹ * ∑ a ∈ Finset.range l, chi q (e1 L j)^a‖ * (l * |pj q j|) ≤ 4 := by
  set z := chi q (e1 L j) with hz
  have z1 : ‖z‖ = 1 := chi_e1 q j
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have n : ‖(l:ℂ)⁻¹‖ = (l:ℝ)⁻¹ := by rw [norm_inv]; simp
  constructor
  · rw [norm_mul, n, inv_mul_le_iff₀ l0, mul_one]
    refine (norm_sum_le _ _).trans ?_; simp [norm_pow, z1]
  · have g := geom_sum_mul z l
    have g2 : ‖∑ a ∈ Finset.range l, z^a‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, g]; refine (norm_sub_le _ _).trans ?_; rw [norm_pow, z1]; norm_num
    have b : |pj q j| ≤ 2 * ‖z - 1‖ := by
      have hc : z.re = Real.cos (pj q j) := by rw [cos_pj, cos_chi]
      have e : ‖z - 1‖^2 = 2 * (1 - Real.cos (pj q j)) := by
        have h1 : z.re * z.re + z.im * z.im = 1 := by have := Complex.normSq_eq_norm_sq z; rw [z1, Complex.normSq_apply] at this; linarith
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hc]; simp; linarith
      have q1 : (pj q j)^2 / 4 ≤ 2 * (1 - Real.cos (pj q j)) := by have := jordan (pj_bd q j); linarith
      refine abs_le_of_sq_le_sq (by rw [mul_pow, e]; linarith) (by positivity)
    rw [norm_mul, n]
    set S := ‖∑ a ∈ Finset.range l, z^a‖
    have S0 : 0 ≤ S := norm_nonneg _
    calc _ = S * |pj q j| := by field_simp
      _ ≤ S * (2 * ‖z - 1‖) := mul_le_mul_of_nonneg_left b S0
      _ ≤ 4 := by linarith
/-- **step 6**, finite size -/
theorem step6 (h : IsState σ) (hT : TransInv σ) (y : Site L) {l : ℕ} (hl : 0 < l) {u : ℝ} (hu : 0 < u) :
    ‖((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, ex σ ((bS L (cz a b))ᴴ * bS L y) - (mZero (bS L) σ : ℂ)‖ ≤ 4 / (l * u) + mPunct (bS L) σ u := by
  let m : Site L → ℂ := fun p => conj (((l:ℂ)⁻¹ * ∑ a ∈ Finset.range l, chi p (e1 L false)^a) * ((l:ℂ)⁻¹ * ∑ b ∈ Finset.range l, chi p (e1 L true)^b))
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have e : ((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, ex σ ((bS L (cz a b))ᴴ * bS L y) = ∑ p, (Ip σ p : ℂ) * (chi p y * m p) := by
    have k : ∀ (p : Site L) (a b : ℕ), chi p (y - cz a b) = chi p y * (conj (chi p (e1 L false)) ^ a * conj (chi p (e1 L true)) ^ b) := fun p a b => by
      rw [sub_eq_add_neg, chi_add, ← chi_conj, show (cz a b : Site L) = a • e1 L false + b • e1 L true by simp [cz, e1], chi_add, chi_nsmul, chi_nsmul, map_mul, map_pow, map_pow]
    simp only [four h hT, k]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [m, map_mul, map_sum, map_pow, map_inv₀, Complex.conj_natCast]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← _root_.sq]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have m0 : m 0 = 1 := by
    have : ∀ x : Site L, chi 0 x = 1 := fun x => by rw [chi_symm, chi_zero]
    simp only [m, this, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (by exact_mod_cast hl.ne')]; simp
  have z0 : (mZero (bS L) σ : ℂ) = (Ip σ 0 : ℂ) * (chi 0 y * m 0) := by rw [m0, chi_symm, chi_zero, mul_one, mul_one]; rfl
  have mb : ∀ p, ‖m p‖ ≤ 1 := fun p => by
    simp only [m]; rw [RCLike.norm_conj, norm_mul]; have a := (geo p false hl).1; have b := (geo p true hl).1
    exact mul_le_one₀ a (norm_nonneg _) b
  have mf : ∀ p, u < pinf p → ‖m p‖ ≤ 4 / (l * u) := fun p hp => by
    simp only [m]; rw [RCLike.norm_conj, norm_mul]; obtain ⟨a1, a2⟩ := geo p false hl; obtain ⟨b1, b2⟩ := geo p true hl
    set A := ‖(l:ℂ)⁻¹ * ∑ a ∈ Finset.range l, chi p (e1 L false)^a‖
    set B := ‖(l:ℂ)⁻¹ * ∑ a ∈ Finset.range l, chi p (e1 L true)^a‖
    have A0 : 0 ≤ A := norm_nonneg _; have B0 : 0 ≤ B := norm_nonneg _
    rw [le_div_iff₀ (by positivity)]
    rcases lt_max_iff.mp hp with hh | hh
    · have : A * (l * u) ≤ A * (l * |pj p false|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.le l0.le) A0
      calc _ = B * (A * (l * u)) := by ring
        _ ≤ 1 * 4 := mul_le_mul b1 (this.trans a2) (by positivity) zero_le_one
        _ = 4 := one_mul _
    · have : B * (l * u) ≤ B * (l * |pj p true|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.le l0.le) B0
      calc _ = A * (B * (l * u)) := by ring
        _ ≤ 1 * 4 := mul_le_mul a1 (this.trans b2) (by positivity) zero_le_one
        _ = 4 := one_mul _
  have cu : ∀ p, ‖chi p y‖ = 1 := fun p => by
    have := chi_unit p y; have h2 : ‖chi p y‖^2 = 1 := by rw [mul_comm, Complex.mul_conj] at this; rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast this
    nlinarith [norm_nonneg (chi p y)]
  rw [e, z0, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  refine (norm_sum_le _ _).trans ?_
  have t : ∀ p ∈ Finset.univ.erase (0 : Site L), ‖(Ip σ p : ℂ) * (chi p y * m p)‖ ≤ Ip σ p * (4 / (l * u)) + if 0 < pinf p ∧ pinf p ≤ u then Ip σ p else 0 := fun p hp => by
    have i0 := Ip_nn h p
    rw [norm_mul, norm_mul, cu, one_mul, Complex.norm_real, Real.norm_of_nonneg i0]
    have q0 : 0 ≤ Ip σ p * (4 / (l * u)) := by positivity
    by_cases hs : pinf p ≤ u
    · have pp : 0 < pinf p := by
        rcases (show 0 ≤ pinf p from (abs_nonneg _).trans (le_max_left _ _)).lt_or_eq with h1 | h1
        · exact h1
        · exact absurd ((pinf_eq_zero p).mp h1.symm) (Finset.ne_of_mem_erase hp)
      rw [if_pos ⟨pp, hs⟩]; have := mul_le_mul_of_nonneg_left (mb p) i0; linarith
    · rw [if_neg fun h => hs h.2, add_zero]; push_neg at hs; exact mul_le_mul_of_nonneg_left (mf p hs) i0
  refine (Finset.sum_le_sum t).trans ?_
  have t0 : ∀ p ∈ (Finset.univ : Finset (Site L)), p ∉ Finset.univ.erase (0 : Site L) → 0 ≤ Ip σ p * (4 / (l * u)) + if 0 < pinf p ∧ pinf p ≤ u then Ip σ p else 0 := fun p _ _ => by
    have i0 := Ip_nn h p; have : 0 ≤ Ip σ p * (4 / (l * u)) := by positivity
    split_ifs <;> linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) t0).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add ?_ (le_of_eq ?_)
  · have := mul_le_mul_of_nonneg_right (Ip_sum h hT) (show 0 ≤ 4 / (l * u) by positivity); linarith
  · unfold mPunct massD; exact Finset.sum_congr rfl fun p _ => by congr 1
end Fou

/-! ## the lemma -/
section Fin
variable {Lk : ℕ → ℕ} [nz : ∀ k, NeZero (Lk k)] {σ : ∀ k, SOp (Lk k)} {y : ∀ k, Site (Lk k)} {U : Ultrafilter ℕ}
lemma nbr (h : Hyp σ U) (hy : Tendsto (fun k => dinf (y k)) U atTop) (m n : ℤ) (j : Bool) :
    Tendsto (fun k => ex (σ k) ((bS (Lk k) (cz m n))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) (cz m n + e1 (Lk k) j))ᴴ * bS (Lk k) (y k))) U (𝓝 0) := by
  let e : ∀ k, Link (Lk k) := fun k => (cz m n, j)
  have far : ∀ R, ∀ᶠ k in U, Disjoint (e k).set (Bl (y k) R) := fun R => by
    filter_upwards [hy.eventually_gt_atTop (max m.natAbs n.natAbs + 1 + R)] with k hk
    rw [Finset.disjoint_left]; intro x hx
    simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, Link.fst, Link.snd, e] at hx
    rcases hx with hx | hx
    · rw [hx]; exact far_of (by omega)
    · have : x = cz (m + if j then 0 else 1) (n + if j then 1 else 0) := by rw [hx]; cases j <;> simp [e1, cz]
      rw [this]; refine far_of ?_; cases j <;> simp <;> omega
  have F := fun G G' hG hG' => far_zero (y := y) h e far G G' hG hG'
  have f11 := F (fun k => s1 (Lk k)) (fun k => s1 (Lk k)) (Or.inl fun _ => rfl) (Or.inl fun _ => rfl)
  have f12 := F (fun k => s1 (Lk k)) (fun k => s2 (Lk k)) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
  have f21 := F (fun k => s2 (Lk k)) (fun k => s1 (Lk k)) (Or.inr fun _ => rfl) (Or.inl fun _ => rfl)
  have f22 := F (fun k => s2 (Lk k)) (fun k => s2 (Lk k)) (Or.inr fun _ => rfl) (Or.inr fun _ => rfl)
  have t := (f11.add f22).add ((f21.sub f12).const_mul Complex.I)
  simp only [add_zero, sub_zero, mul_zero] at t
  refine t.congr fun k => ?_
  have b1 : ∀ x : Site (Lk k), bS (Lk k) x = s1 (Lk k) x - Complex.I • s2 (Lk k) x := fun x => by rw [s1_S, s2_S]; exact bS_S x
  have b2 : ∀ x : Site (Lk k), (bS (Lk k) x)ᴴ = s1 (Lk k) x + Complex.I • s2 (Lk k) x := fun x => by rw [s1_S, s2_S]; exact bSs_S x
  rw [b2, b2, b1]; show _ + Complex.I * _ = _
  have a : ∀ A1 A2 A1' A2' B1 B2 : SOp (Lk k), ex (σ k) ((A1 + Complex.I • A2) * (B1 - Complex.I • B2)) - ex (σ k) ((A1' + Complex.I • A2') * (B1 - Complex.I • B2))
      = ex (σ k) ((A1 - A1') * B1) + ex (σ k) ((A2 - A2') * B2) + Complex.I * (ex (σ k) ((A2 - A2') * B1) - ex (σ k) ((A1 - A1') * B2)) := fun A1 A2 A1' A2' B1 B2 => by
    simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ex_add', ex_sub', ex_smul']
    linear_combination (ex (σ k) (A2' * B2) - ex (σ k) (A2 * B2)) * Complex.I_sq
  exact (a _ _ _ _ _ _).symm
lemma cz_all (h : Hyp σ U) (hy : Tendsto (fun k => dinf (y k)) U atTop) (a b : ℕ) :
    Tendsto (fun k => ex (σ k) ((bS (Lk k) (cz a b))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k))) U (𝓝 0) := by
  have st : ∀ (m n m' n' : ℕ) (j : Bool), (∀ k, (cz m n + e1 (Lk k) j : Site (Lk k)) = cz m' n') →
      Tendsto (fun k => ex (σ k) ((bS (Lk k) (cz m n))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k))) U (𝓝 0) →
      Tendsto (fun k => ex (σ k) ((bS (Lk k) (cz m' n'))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k))) U (𝓝 0) := fun m n m' n' j hj ht => by
    have := ht.sub (nbr h hy m n j); rw [sub_zero] at this
    exact this.congr fun k => by rw [hj]; ring
  induction a with
  | zero =>
    induction b with
    | zero => refine tendsto_const_nhds.congr fun k => ?_
              rw [show (cz ((0:ℕ):ℤ) ((0:ℕ):ℤ) : Site (Lk k)) = 0 by simp [cz], sub_self]
    | succ b ih => exact st 0 b 0 (b+1) true (fun k => by simp [cz, e1]) ih
  | succ a ih => exact st a b (a+1) b false (fun k => by simp [cz, e1]) ih
end Fin

theorem I_15_proof : I_15 := by
  intro Lk nz σ y hE hL hst htr hexc hp hy
  haveI := nz
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have h : Hyp σ U := ⟨hst, htr, hE, hU (hL.eventually_ge_atTop 4), hexc.mono_left hU⟩
  have hy' := hy.mono_left hU
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, hm⟩ := hp (ε/4) (by positivity)
  obtain ⟨l, hl⟩ := exists_nat_gt (16 / (ε * u))
  have l0 : (0:ℝ) < l := lt_trans (by positivity) hl
  have l1 : 0 < l := by exact_mod_cast l0
  have b1 : 4 / (l * u) ≤ ε/4 := by
    rw [div_lt_iff₀ (by positivity)] at hl
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have T : Tendsto (fun k => ((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, (ex (σ k) ((bS (Lk k) (cz a b))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k)))) U (𝓝 0) := by
    have := (tendsto_finset_sum (Finset.range l) fun a _ => tendsto_finset_sum (Finset.range l) fun b _ => cz_all h hy' a b).const_mul (((l:ℂ)⁻¹)^2)
    simpa using this
  rw [Metric.tendsto_nhds] at T
  filter_upwards [T (ε/4) (by positivity), hU hm] with k h1 h2
  rw [dist_zero_right] at h1 ⊢
  have s6 := step6 (hst k) (htr k) (y k) l1 hu
  have e : ((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, (ex (σ k) ((bS (Lk k) (cz a b))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k)))
      = ((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, ex (σ k) ((bS (Lk k) (cz a b))ᴴ * bS (Lk k) (y k)) - ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (l:ℂ) ≠ 0 := by exact_mod_cast l1.ne'
    field_simp
  rw [e] at h1
  set X := ((l:ℂ)⁻¹)^2 * ∑ a ∈ Finset.range l, ∑ b ∈ Finset.range l, ex (σ k) ((bS (Lk k) (cz a b))ᴴ * bS (Lk k) (y k))
  set g := ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k))
  have : g - (mZero (bS (Lk k)) (σ k) : ℂ) = (X - (mZero (bS (Lk k)) (σ k) : ℂ)) - (X - g) := by ring
  rw [this]; have := norm_sub_le (X - (mZero (bS (Lk k)) (σ k) : ℂ)) (X - g); linarith
#print axioms I_15_proof
end FH.HX
