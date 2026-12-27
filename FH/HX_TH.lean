/-
FH.HX_TH: (H32) and the sum over dyadic shells for the pure model.
-/
import FH.HX_TG

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section W
variable {L : ℕ} [NeZero L]
/-- the hypotheses of the wedge for one filter -/
structure Wd (C0 β μ M : ℝ) (g : SOp L) (J : Site L → ℝ) : Prop where
  C1 : 1 ≤ C0
  L4 : 4 ≤ L
  M0 : 0 < M
  ML : M^4 = L
  bN : Nn L ≤ β
  g1 : opN g ≤ 1
  gc : Chg 0 g
  gm : Mom 0 g
  hp : ((Nn L)⁻¹)^4 ≤ dG β (Hm L μ) g
  hE : EG β (Hm L μ) g ≤ dG β (Hm L μ) g * (C0 * (M⁻¹)^7)
  J0 : ∀ q, 0 ≤ J q
  J2 : ∑ q, J q ≤ 2
  hA : ∀ q, EG β (Hm L μ) (bp (bS L) q * g) ≤ dG β (Hm L μ) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q))
  hA' : ∀ q, EG β (Hm L μ) ((bp (bS L) q)ᴴ * g) ≤ dG β (Hm L μ) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q))
  hz : ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hm L μ) - (h:ℂ) • Jj (bS L) j) ≤ Real.exp (β * (C0 * (M⁻¹)^4)) * pf β (two (Hm L μ))
def KW (C0 : ℝ) : ℝ := 4 * (3 * (40 * (3 * C0 + 32)^2)) + 4
lemma KW_nn (C0 : ℝ) : 4 ≤ KW C0 := by unfold KW; nlinarith [sq_nonneg (3 * C0 + 32)]
variable {C0 β μ M : ℝ} {g : SOp L} {J : Site L → ℝ}
theorem shell_sum (w : Wd C0 β μ M g J) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) :
    ∑ q ∈ Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u), dG β (Hm L μ) (bp (bS L) q * g) ≤ KW C0 * Real.sqrt u * dG β (Hm L μ) g := by
  classical
  set p := dG β (Hm L μ) g with hp
  have hN := Nn_pos (L := L)
  have p0 : 0 ≤ p := dG_nn _
  set a : Site L → ℝ := fun q => dG β (Hm L μ) (bp (bS L) q * g) with ha
  have a0 : ∀ q, 0 ≤ a q := fun q => dG_nn _
  set Sh := Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u)
  let W : ℝ → Bool → Finset (Site L) := fun s j => Sh.filter fun q => (u/2 < s * pj q j ∧ s * pj q j ≤ u) ∧ 4 / Nn L * p ≤ a q
  set X := 3 * (40 * (3 * C0 + 32)^2) * Real.sqrt u * p with hX
  have wb : ∀ s j, (s = 1 ∨ s = -1) → ∑ q ∈ W s j, a q ≤ X := fun s j hs =>
    wedge_core w.C1 w.L4 w.M0 w.ML w.bN w.g1 w.gc w.gm w.hp w.hE w.J0 w.J2 w.hA w.hA' w.hz hu hu2 hs j (W s j)
      (fun q hq => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2, (Finset.mem_filter.mp hq).2.1⟩) (fun q hq => (Finset.mem_filter.mp hq).2.2)
  have pt : ∀ q ∈ Sh, a q ≤ 4 / Nn L * p + ((if q ∈ W 1 false then a q else 0) + (if q ∈ W 1 true then a q else 0) + (if q ∈ W (-1) false then a q else 0) + (if q ∈ W (-1) true then a q else 0)) := fun q hq => by
    have nn : ∀ s j, 0 ≤ (if q ∈ W s j then a q else 0) := fun s j => by split_ifs; exacts [a0 q, le_rfl]
    have n1 := nn 1 false; have n2 := nn 1 true; have n3 := nn (-1) false; have n4 := nn (-1) true
    have p4 : 0 ≤ 4 / Nn L * p := by positivity
    by_cases hc : 4 / Nn L * p ≤ a q
    swap
    · push_neg at hc; linarith
    have hs := (Finset.mem_filter.mp hq).2
    have m : ∀ s j, (u/2 < s * pj q j ∧ s * pj q j ≤ u) → (if q ∈ W s j then a q else 0) = a q := fun s j h => if_pos (Finset.mem_filter.mpr ⟨hq, h, hc⟩)
    have key : ∀ j, pinf q = |pj q j| → a q ≤ (if q ∈ W 1 j then a q else 0) + (if q ∈ W (-1) j then a q else 0) := fun j hj => by
      rw [hj] at hs
      rcases abs_cases (pj q j) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [m 1 j (by rw [one_mul, ← e]; exact hs)]; linarith [nn (-1) j]
      · rw [m (-1) j (by rw [neg_one_mul, ← e]; exact hs)]; linarith [nn 1 j]
    rcases max_choice |pj q false| |pj q true| with h | h
    · have := key false h; linarith
    · have := key true h; linarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have fl : ∀ s j, (s = 1 ∨ s = -1) → ∑ q ∈ Sh, (if q ∈ W s j then a q else 0) ≤ X := fun s j hs => by
    rw [← Finset.sum_filter]
    have : Sh.filter (fun q => q ∈ W s j) = W s j := by
      ext q; simp only [Finset.mem_filter, W]; tauto
    rw [this]; exact wb s j hs
  have c := shell_card hu Sh fun q hq => (Finset.mem_filter.mp hq).2
  have c' : (Sh.card : ℝ) * (4 / Nn L * p) ≤ 4 * Real.sqrt u * p := by
    have su : u^2 ≤ Real.sqrt u := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hu.le]
      calc (u^2)^2 = u^4 := by ring
        _ ≤ u := pow_le_of_le_one hu.le (by linarith) (by norm_num)
    calc (Sh.card : ℝ) * (4 / Nn L * p) ≤ (u^2 * Nn L) * (4 / Nn L * p) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 4 * u^2 * p := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p0
  have f1 := fl 1 false (Or.inl rfl); have f2 := fl 1 true (Or.inl rfl); have f3 := fl (-1) false (Or.inr rfl); have f4 := fl (-1) true (Or.inr rfl)
  have : KW C0 * Real.sqrt u * p = 4 * X + 4 * Real.sqrt u * p := by rw [hX]; unfold KW; ring
  rw [this]; linarith
theorem mode_sum (w : Wd C0 β μ M g J) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) :
    ∑ q ∈ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hm L μ) (bp (bS L) q * g) ≤ 4 * KW C0 * Real.sqrt u * dG β (Hm L μ) g := by
  classical
  have p0 : 0 ≤ dG β (Hm L μ) g := dG_nn _
  have K0 := KW_nn C0
  have L0 : (0:ℝ) < L := Lpos
  have hπ := Real.pi_pos
  have ind : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1/2 → u ≤ 2^n * (Real.pi / L) → ∑ q ∈ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hm L μ) (bp (bS L) q * g) ≤ 4 * KW C0 * Real.sqrt u * dG β (Hm L μ) g := by
    intro n; induction n with
    | zero =>
      intro u hu hu2 h
      rw [Finset.filter_false_of_mem, Finset.sum_empty]
      · have := Real.sqrt_nonneg u; positivity
      · rintro q _ ⟨h1, h2⟩
        have g := pinf_grid h1
        have : 0 < Real.pi / L := by positivity
        have e : 2 * Real.pi / L = 2 * (Real.pi / L) := by ring
        rw [e] at g; rw [pow_zero, one_mul] at h; linarith
    | succ n ih =>
      intro u hu hu2 h
      have h1 := ih (u/2) (by linarith) (by linarith) (by rw [pow_succ] at h; linarith)
      have h2 := shell_sum w hu hu2
      have e : Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u) = Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u) ∪ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u/2) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, b⟩; rcases lt_or_ge (u/2) (pinf q) with c | c
          · exact Or.inl ⟨c, b⟩
          · exact Or.inr ⟨a, c⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨by linarith, b⟩
          · exact ⟨a, by linarith⟩
      rw [e, Finset.sum_union]
      swap
      · rw [Finset.disjoint_filter]; rintro q _ ⟨a, _⟩ ⟨_, b⟩; linarith
      have s : Real.sqrt (u/2) ≤ 3/4 * Real.sqrt u := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hu.le]; linarith
      have s2 := mul_le_mul_of_nonneg_left s (show 0 ≤ 4 * KW C0 * dG β (Hm L μ) g by positivity)
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u / (Real.pi / L)) (show (1:ℝ) < 2 by norm_num)
  exact ind n u hu hu2 (by rw [div_lt_iff₀ (by positivity)] at hn; exact hn.le)
end W
end FH.HX.Pm
#print axioms FH.HX.Pm.mode_sum
