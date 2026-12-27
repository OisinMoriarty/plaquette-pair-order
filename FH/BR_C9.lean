/-
FH.BR_C9: **Lemma C.9 (l. 1205), PROVED** as encoded in `C_9`: absolute convergence of (C5) in a finite volume, for every path model. 
-/
import FH.C_Stmt
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.C Classical

theorem tsum_fin_prod {ι : Type*} (f : ι → ℝ≥0∞) : ∀ n : ℕ, ∑' A : Fin n → ι, ∏ i, f (A i) = (∑' a, f a) ^ n
  | 0 => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ι) fun A h => absurd (Subsingleton.elim _ _) h]; simp
  | n + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).tsum_eq, ENNReal.tsum_prod']
    have : ∀ a : ι, ∑' A : Fin n → ι, ∏ i, f ((Fin.consEquiv fun _ : Fin (n + 1) => ι) (a, A) i) = f a * (∑' a, f a) ^ n := by
      intro a
      rw [← tsum_fin_prod f n, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun A => ?_
      rw [Fin.prod_univ_succ]; rfl
    rw [tsum_congr this, ENNReal.tsum_mul_right, pow_succ, mul_comm]

theorem C_9_holds : C_9 := by
  intro M g c U F lam₀ v δ hl hc0 _ _ hcr hδ hU hF hf hfs hB y hy
  set N : ℕ := Fintype.card M.Cell
  -- a priori mass of the family
  let bk : F.ι → ℝ≥0∞ := fun a => er ((F.lab a).book c.c₀)
  have bk0 : ∀ a, 0 ≤ (F.lab a).book c.c₀ := fun a => mul_nonneg (hF a).2.1 (Real.exp_pos _).le
  have hbk : ∑' a, bk a ≤ N := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    calc ∑ a ∈ T, bk a ≤ ∑ a ∈ T, ∑ z : M.Cell, (if z ∈ (F.lab a).S then bk a else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          obtain ⟨z, hz⟩ := (hF a).1
          have := Finset.single_le_sum (f := fun z => if z ∈ (F.lab a).S then bk a else 0) (fun _ _ => zero_le _) (Finset.mem_univ z)
          simpa [hz] using this
      _ = ∑ z : M.Cell, ∑ a ∈ T.filter (fun a => z ∈ (F.lab a).S), bk a := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z : M.Cell, 1 := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h := hB z (T.filter fun a => z ∈ (F.lab a).S) fun a ha => (Finset.mem_filter.1 ha).2
          simp only [bk, er]
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => bk0 a, ENNReal.ofReal_le_one]
          refine (Finset.sum_le_sum fun a _ => ?_).trans h
          exact le_mul_of_one_le_right (bk0 a) (Real.one_le_exp (mul_nonneg hl (Nat.cast_nonneg _)))
      _ = N := by simp [N]
  -- the crude bound of the whole volume
  let K : ℝ≥0∞ := er (Real.exp v) * er (Real.exp (c.Cn * Fintype.card M.Cell)) * er (Real.exp (c.c₀ * (|v| * N)))
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have term : ∀ (n : ℕ) (A : Fin n → F.ι), (if Pairwise fun i j => Disjoint (F.lab (A i)).S (F.lab (A j)).S then
      ∫⁻ θ, ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (U.tot y ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1)).re *
        ∏ i, ‖(F.lab (A i)).f ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) (θ i).1 (θ i).2 y‖)
        ∂M.mu g (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) ∂Measure.pi fun i => (F.lab (A i)).π else 0) ≤
      if n ≤ N then K * ∏ i, bk (A i) else 0 := by
    intro n A
    split
    swap
    · exact zero_le _
    next hdis =>
    -- disjoint supports
    have hcard : ∑ i, (F.lab (A i)).S.card ≤ N := by
      rw [← Finset.card_biUnion fun i _ j _ h => hdis h]; exact Finset.card_le_univ _
    have hn : n ≤ N := by
      refine le_trans ?_ hcard
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) (fun i => (F.lab (A i)).S.card) 1 fun i _ => Finset.card_pos.2 (hF (A i)).1
      simpa using this
    rw [if_pos hn]
    haveI : ∀ i, IsProbabilityMeasure ((F.lab (A i)).π) := fun i => (hF (A i)).2.2
    have A0 : ∀ i, 0 ≤ (F.lab (A i)).A := fun i => (hF (A i)).2.1
    -- product of the amplitudes
    have hA : ∏ i, (F.lab (A i)).A ≤ Real.exp (c.c₀ * (|v| * N)) * ∏ i, (F.lab (A i)).book c.c₀ := by
      have e : ∀ i, (F.lab (A i)).A = Real.exp (c.c₀ * (F.lab (A i)).fsum) * (F.lab (A i)).book c.c₀ := fun i => by
        unfold Label.book; rw [mul_left_comm, ← Real.exp_add]; simp
      rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, ← Real.exp_sum]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ => bk0 _)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      calc ∑ i, (F.lab (A i)).fsum ≤ ∑ i, |v| * (F.lab (A i)).S.card := Finset.sum_le_sum fun i _ =>
            (hfs _).trans (mul_le_mul_of_nonneg_right (le_abs_self v) (Nat.cast_nonneg _))
        _ = |v| * ((∑ i, (F.lab (A i)).S.card : ℕ) : ℝ) := by rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ |v| * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (abs_nonneg _)
    have inner : ∀ θ : ∀ i, (F.lab (A i)).Θ, ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (U.tot y ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1)).re *
        ∏ i, ‖(F.lab (A i)).f ω (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) (θ i).1 (θ i).2 y‖)
        ∂M.mu g (Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1) ≤ K * ∏ i, bk (A i) := by
      intro θ
      set G := Finset.univ.biUnion fun i => (F.lab (A i)).marks (θ i).1
      have h1 := hcr.tot G y (hy.trans hδ)
      calc _ ≤ ∫⁻ ω, er (Real.exp v * ∏ i, (F.lab (A i)).A) * er (‖M.w y ω‖ * Real.exp (M.Ko Finset.univ ω)) ∂M.mu g G := by
            refine lintegral_mono fun ω => ?_
            simp only [er]
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => A0 i))]
            refine ENNReal.ofReal_le_ofReal ?_
            have a1 : Real.exp (U.tot y ω G).re ≤ Real.exp v := Real.exp_le_exp.2 (hU y ω G hy)
            have a2 : ∏ i, ‖(F.lab (A i)).f ω G (θ i).1 (θ i).2 y‖ ≤ ∏ i, (F.lab (A i)).A :=
              Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hf _ _ _ _ _ _ hy
            have a3 : 1 ≤ Real.exp (M.Ko Finset.univ ω : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
            have a4 : 0 ≤ ∏ i, (F.lab (A i)).A := Finset.prod_nonneg fun i _ => A0 i
            calc _ ≤ ‖M.w y ω‖ * Real.exp v * ∏ i, (F.lab (A i)).A := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left a1 (norm_nonneg _)) a2 (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
              _ ≤ (‖M.w y ω‖ * Real.exp v * ∏ i, (F.lab (A i)).A) * Real.exp (M.Ko Finset.univ ω : ℝ) :=
                  le_mul_of_one_le_right (mul_nonneg (by positivity) a4) a3
              _ = _ := by ring
        _ = er (Real.exp v * ∏ i, (F.lab (A i)).A) * ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (M.Ko Finset.univ ω)) ∂M.mu g G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ er (Real.exp v * (Real.exp (c.c₀ * (|v| * N)) * ∏ i, (F.lab (A i)).book c.c₀)) * er (Real.exp (c.Cn * Fintype.card M.Cell)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le)) h1
        _ = K * ∏ i, bk (A i) := by
            simp only [K, bk, er]
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun i _ => bk0 _]; ring
    refine (lintegral_mono inner).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- the sum over lists of length at most `N`
  have hlen : ∀ n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * ∑' A : Fin n → F.ι, (if n ≤ N then K * ∏ i, bk (A i) else 0) ≤ if n ∈ Finset.range (N + 1) then K * (N : ℝ≥0∞) ^ n else 0 := by
    intro n
    by_cases h : n ≤ N
    · simp only [if_pos h, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le h))]
      rw [ENNReal.tsum_mul_left, tsum_fin_prod]
      have h1 : (n.factorial : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero)
      exact (mul_le_of_le_one_left (zero_le _) h1).trans (mul_le_mul_left' (pow_le_pow_left' hbk n) _)
    · simp [h]
  refine (ENNReal.tsum_le_tsum fun n => (mul_le_mul_left' (ENNReal.tsum_le_tsum (term n)) _).trans (hlen n)).trans_lt ?_
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => if_neg hn]
  refine ENNReal.sum_lt_top.2 fun n hn => ?_
  rw [if_pos hn]
  exact ENNReal.mul_lt_top hKt.lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top N))

#print axioms C_9_holds
end FH.BR
