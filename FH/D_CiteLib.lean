/-
FH.D_CiteLib: small analytic lemmas and the citation interfaces (E.15(7), placement of pins) for FH.D_Cite.
-/
import FH.D_ClassA
import FH.D_Flux
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

/-! ## Densities constant on the tiles of one level -/

/-- The flux system of the measure `ϱ dA` with `ϱ` constant on the tiles of level `j₀`, given by its masses `r` there. -/
def dyad (j₀ : ℕ) (r : Tile → ℝ) (T : Tile) : ℝ :=
  if j₀ ≤ T.j then r ⟨T.f, j₀, T.k1 / 2 ^ (T.j - j₀), T.k2 / 2 ^ (T.j - j₀)⟩ / 4 ^ (T.j - j₀)
  else ∑ A ∈ (tilesAt j₀).filter (fun A => A.f = T.f ∧ A.k1 / 2 ^ (j₀ - T.j) = T.k1 ∧ A.k2 / 2 ^ (j₀ - T.j) = T.k2), r A

theorem anc_mem {j₀ : ℕ} {T : Tile} (hT : TileIdx T) (h : j₀ ≤ T.j) :
    (⟨T.f, j₀, T.k1 / 2 ^ (T.j - j₀), T.k2 / 2 ^ (T.j - j₀)⟩ : Tile) ∈ tilesAt j₀ := by
  have e : 2 ^ T.j = 2 ^ j₀ * 2 ^ (T.j - j₀) := by rw [← pow_add]; congr 1; omega
  refine mem_tilesAt_D.2 ⟨rfl, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← e]; exact hT.1
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← e]; exact hT.2

theorem dyad_tendsto {j₀ : ℕ} {r : ℕ → Tile → ℝ} {r' : Tile → ℝ}
    (h : ∀ A ∈ tilesAt j₀, Tendsto (fun n => r n A) atTop (𝓝 (r' A))) {T : Tile} (hT : TileIdx T) :
    Tendsto (fun n => dyad j₀ (r n) T) atTop (𝓝 (dyad j₀ r' T)) := by
  unfold dyad
  split_ifs with hj
  · exact (h _ (anc_mem hT hj)).div_const _
  · exact tendsto_finset_sum _ fun A hA => h A (Finset.mem_filter.1 hA).1

theorem dyad_div (j₀ : ℕ) (r : Tile → ℝ) (x : ℝ) (T : Tile) :
    dyad j₀ (fun A => r A / x) T = dyad j₀ r T / x := by
  unfold dyad
  split_ifs
  · rw [div_div, div_div, mul_comm]
  · rw [Finset.sum_div]

theorem dyad_le {j₀ : ℕ} {r : Tile → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ A ∈ tilesAt j₀, |r A| ≤ M) {T : Tile}
    (hT : TileIdx T) : |dyad j₀ r T| ≤ 6 * 16 ^ j₀ * M / 4 ^ T.j := by
  have h16 : (16 : ℝ) ^ j₀ = 4 ^ j₀ * 4 ^ j₀ := by rw [← mul_pow]; norm_num
  have h1 : (1 : ℝ) ≤ 4 ^ j₀ := one_le_pow₀ (by norm_num)
  unfold dyad
  split_ifs with hj
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (T.j - j₀)), div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (4 : ℝ) ^ T.j = 4 ^ j₀ * 4 ^ (T.j - j₀) := by rw [← pow_add]; congr 1; omega
    rw [e, h16]
    have := h _ (anc_mem hT hj)
    have hp : (0 : ℝ) < 4 ^ (T.j - j₀) := by positivity
    calc _ ≤ M * (4 ^ j₀ * 4 ^ (T.j - j₀)) := by gcongr
      _ = (1 * 1) * (M * 4 ^ j₀ * 4 ^ (T.j - j₀)) := by ring
      _ ≤ (6 * 4 ^ j₀) * (M * 4 ^ j₀ * 4 ^ (T.j - j₀)) := by gcongr; norm_num
      _ = _ := by ring
  · have hc := card_tilesAt j₀
    have h2 : |∑ A ∈ (tilesAt j₀).filter (fun A => A.f = T.f ∧ A.k1 / 2 ^ (j₀ - T.j) = T.k1 ∧ A.k2 / 2 ^ (j₀ - T.j) = T.k2), r A|
        ≤ 6 * 4 ^ j₀ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ M h).trans ?_
      rw [nsmul_eq_mul]; gcongr
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity), h16]
    have : (4 : ℝ) ^ T.j ≤ 4 ^ j₀ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 6 * 4 ^ j₀ * M * 4 ^ j₀ := by gcongr
      _ = _ := by ring

theorem tot_dyad (j₀ : ℕ) (r : Tile → ℝ) : tot (dyad j₀ r) = ∑ A ∈ tilesAt j₀, r A := by
  unfold tot
  rcases Nat.eq_zero_or_pos j₀ with rfl | hj
  · refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨h0, h1, h2⟩ := mem_tilesAt_D.1 hT
    obtain ⟨f, j, k1, k2⟩ := T
    simp only at h0 h1 h2; subst h0
    simp [dyad]
  · rw [sum_tilesAt_zero, ← Finset.sum_fiberwise_of_maps_to (s := tilesAt j₀) (t := (Finset.univ : Finset Face)) (g := fun A => A.f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold dyad
    rw [if_neg (show ¬ j₀ ≤ 0 by omega)]
    refine Finset.sum_congr (Finset.filter_congr fun A hA => ?_) fun _ _ => rfl
    obtain ⟨h0, h1, h2⟩ := mem_tilesAt_D.1 hA
    simp only [Nat.sub_zero, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, and_true]

/-! ## Interfaces -/

/-- (E1): `q` convex with quadratic bounds. -/
def E1 (q : V3_D → ℝ) : Prop := ConvexOn ℝ Set.univ q ∧ ∃ cq Cq : ℝ, 0 < cq ∧ ∀ z, cq * V3_D.sq z ≤ q z ∧ q z ≤ Cq * V3_D.sq z
/-- a flux system with (E14), i.e. `ℓ ∈ H^{-1/2}` in the form Part D uses. -/
def E14 (l : FluxSys_D) : Prop := Additive l ∧ ∃ α A : ℝ, 0 < α ∧ α < 1 ∧
  ∀ J : ℕ, ∑ j ∈ Finset.range J, (2 : ℝ) ^ (α * j) * ∑ T ∈ tilesAt j, 2 ^ j * l T ^ 2 ≤ A

/-- **Theorem E.15(7)** (line 1652), for `ℓ` with (E14): a feasible pair `(J, ϱ dA)`, `ϱ` constant on the tiles of a
level `j₀` (masses `r`), `∫ϱ = m`, sign constraint at `λ = ∞`, cost below any number above `𝒞_λ(ℓ)`. The relation (E17)
is written `J·n = ℓ - ϱ dA`. -/
def E_15_7 : Prop := ∀ q, E1 q → ∀ l, E14 l → ∀ lm : ℝ≥0∞, 0 < lm → ∀ C : ℝ, Clam q l lm < ENNReal.ofReal C →
  ∃ (J : V3_D → V3_D) (j₀ : ℕ) (r : Tile → ℝ), L2 J ∧ IsNormal J (fun T => l T - dyad j₀ r T) ∧
    ∑ A ∈ tilesAt j₀, r A = tot l ∧
    (lm = ⊤ → (0 ≤ tot l ∧ ∀ A ∈ tilesAt j₀, 0 ≤ r A) ∨ (tot l ≤ 0 ∧ ∀ A ∈ tilesAt j₀, r A ≤ 0)) ∧
    costI q J + (if lm = ⊤ then 0 else lm * ENNReal.ofReal (∑ A ∈ tilesAt j₀, |r A| - |tot l|)) < ENNReal.ofReal C

/-- **Core_placement** (lines 3490, "Inside each tile distribute the pins down the dyadic hierarchy by equal four-way
splits with floors and ceilings … at most one pin per elementary tile … each at a nonreserved site in the collar", and
the choice of slots of D.18). It is a statement about one box and one record, with no kernel and no limit: given
integers `n A ≥ 0` and signs on the tiles of level `j₀`, with `n A` at most the number of elementary tiles in `A`, there
are pins with slots as in D.18 such that every dyadic tile `T` carries the equal share of the pins up to 1, for every
choice of times in the slots. It does not assume any test, (Q), or flux bound for the new record. -/
def Core_placement (P₀ : Params) (c : DConst) : Prop := ∀ j₀ : ℕ, ∃ D₀ : ℝ, ∀ S : State, StateOk P₀ c S →
  ∀ (Q : Box) (lam : Record), Q.IsCube → D₀ ≤ Q.s → WellFormed Q lam → test2 S.P (tol₀ S.P) Q lam →
  ∀ (n : Tile → ℕ) (sg : Tile → ℤ), (∀ A, sg A = 1 ∨ sg A = -1) →
    (∀ A ∈ tilesAt j₀, (n A : ℝ) ≤ 4 ^ (lastLevel S.P.B Q.s - j₀)) →
  ∃ (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ), PinSlots S.P c.Csep Q lam u f s ∧
    N = ∑ A ∈ tilesAt j₀, n A ∧ ∑ i, (u i).dn = ∑ A ∈ tilesAt j₀, sg A * n A ∧
    ∀ t ∈ slotSet c.Csep Q s, ∀ T ∈ allTiles S.P.B Q,
      |((pinsOn u f t Q T).length : ℝ) - dyad j₀ (fun A => (n A : ℝ)) T| ≤ 1 ∧
      |(sumDn (pinsOn u f t Q T) : ℝ) - dyad j₀ (fun A => ((sg A * n A : ℤ) : ℝ)) T| ≤ 1

/-! ## The integers `n_P` of the proof of D.19 (proved) -/

/-- "`n_P` an integer within 1 of `aD²|ϱ_P||P|`, adjusted on one tile so that the signed sum is `m_D`". The adjusted
tile must have `ϱ_P ≠ 0` (the text does not say so); if `ϱ ≡ 0` all `|m_D|` pins have the sign of `m_D`. -/
theorem exists_counts {S : Finset Tile} (hS : S.Nonempty) (r : Tile → ℝ) (m : ℕ → ℤ) (x : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (hm : Tendsto (fun n => (m n : ℝ) / x n) atTop (𝓝 (∑ A ∈ S, r A))) :
    ∃ (nA : ℕ → Tile → ℕ) (sg : ℕ → Tile → ℤ), (∀ n A, sg n A = 1 ∨ sg n A = -1) ∧
      (∀ᶠ n in atTop, ∑ A ∈ S, sg n A * nA n A = m n) ∧
      (∀ A ∈ S, Tendsto (fun n => ((sg n A * nA n A : ℤ) : ℝ) / x n) atTop (𝓝 (r A))) ∧
      (∀ A ∈ S, Tendsto (fun n => (nA n A : ℝ) / x n) atTop (𝓝 |r A|)) ∧
      ((∀ A ∈ S, 0 ≤ r A) ∨ (∀ A ∈ S, r A ≤ 0) → ∀ᶠ n in atTop, ((∑ A ∈ S, nA n A : ℕ) : ℤ) = |m n|) := by
  classical
  have hx0 : ∀ᶠ n in atTop, 0 < x n := hx.eventually_gt_atTop 0
  by_cases hr : ∀ A ∈ S, r A = 0
  · obtain ⟨A₀, hA₀⟩ := hS
    have hsum : ∑ A ∈ S, r A = 0 := Finset.sum_eq_zero hr
    rw [hsum] at hm
    have hsgn : ∀ n, (if 0 ≤ m n then (1 : ℤ) else -1) * ((m n).natAbs : ℤ) = m n := by
      intro n; split_ifs with h <;> omega
    refine ⟨fun n A => if A = A₀ then (m n).natAbs else 0, fun n _ => if 0 ≤ m n then 1 else -1, ?_, ?_, ?_, ?_, ?_⟩
    · intro n A; simp only; split_ifs <;> simp
    · refine Eventually.of_forall fun n => ?_
      rw [Finset.sum_eq_single A₀ (fun A _ h => by simp [h]) (fun h => absurd hA₀ h)]
      simpa using hsgn n
    · intro A hA
      rw [hr A hA]
      by_cases h : A = A₀
      · simp only [h, if_true, hsgn]; exact hm
      · simp only [h, if_false, Nat.cast_zero, mul_zero, Int.cast_zero, zero_div]; exact tendsto_const_nhds
    · intro A hA
      rw [hr A hA, abs_zero]
      by_cases h : A = A₀
      · simp only [h, if_true]
        have := hm.abs
        rw [abs_zero] at this
        refine this.congr' ?_
        filter_upwards [hx0] with n hn
        rw [abs_div, abs_of_pos hn]
        congr 1
        rw [Nat.cast_natAbs]; push_cast; rfl
      · simp only [h, if_false, Nat.cast_zero, zero_div]; exact tendsto_const_nhds
    · intro _
      refine Eventually.of_forall fun n => ?_
      rw [Finset.sum_eq_single A₀ (fun A _ h => by simp [h]) (fun h => absurd hA₀ h)]
      simp
  · push_neg at hr
    obtain ⟨A₀, hA₀, hr0⟩ := hr
    set sg : Tile → ℤ := fun A => if 0 ≤ r A then 1 else -1 with hsg
    have hsgR : ∀ A, (sg A : ℝ) * |r A| = r A := by
      intro A; simp only [hsg]; split_ifs with h
      · simp [abs_of_nonneg h]
      · push_neg at h; simp [abs_of_neg h]
    have hsg2 : ∀ A, sg A * sg A = 1 := by intro A; simp only [hsg]; split_ifs <;> norm_num
    set fl : ℕ → Tile → ℕ := fun n A => ⌊|r A| * x n⌋₊ with hfl
    have hflT : ∀ A, Tendsto (fun n => (fl n A : ℝ) / x n) atTop (𝓝 |r A|) := fun A =>
      (tendsto_nat_floor_mul_div_atTop (abs_nonneg (r A))).comp hx
    set y : ℕ → ℤ := fun n => sg A₀ * (m n - ∑ A ∈ S.erase A₀, sg A * fl n A) with hy
    have hyT : Tendsto (fun n => (y n : ℝ) / x n) atTop (𝓝 |r A₀|) := by
      have h1 : Tendsto (fun n => (sg A₀ : ℝ) * ((m n : ℝ) / x n - ∑ A ∈ S.erase A₀, (sg A : ℝ) * ((fl n A : ℝ) / x n)))
          atTop (𝓝 ((sg A₀ : ℝ) * (∑ A ∈ S, r A - ∑ A ∈ S.erase A₀, (sg A : ℝ) * |r A|))) :=
        (hm.sub (tendsto_finset_sum _ fun A _ => (hflT A).const_mul _)).const_mul _
      have e : (sg A₀ : ℝ) * (∑ A ∈ S, r A - ∑ A ∈ S.erase A₀, (sg A : ℝ) * |r A|) = |r A₀| := by
        rw [Finset.sum_congr rfl fun A _ => hsgR A, ← Finset.add_sum_erase S r hA₀, add_sub_cancel_right]
        nth_rewrite 1 [← hsgR A₀]
        have : (sg A₀ : ℝ) * sg A₀ = 1 := by exact_mod_cast hsg2 A₀
        rw [← mul_assoc, this, one_mul]
      rw [e] at h1
      refine h1.congr fun n => ?_
      simp only [hy]; push_cast
      rw [mul_div_assoc, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
    have hypos : ∀ᶠ n in atTop, 0 < y n := by
      filter_upwards [hyT.eventually_const_lt (abs_pos.2 hr0), hx0] with n h1 h2
      have := (div_pos_iff_of_pos_right h2).1 h1
      exact_mod_cast this
    set nA : ℕ → Tile → ℕ := fun n A => if A = A₀ then (y n).toNat else fl n A with hnA
    have hnAT : ∀ A ∈ S, Tendsto (fun n => (nA n A : ℝ) / x n) atTop (𝓝 |r A|) := by
      intro A _
      by_cases h : A = A₀
      · subst h
        refine hyT.congr' ?_
        filter_upwards [hypos] with n hn
        simp only [hnA, if_true]
        congr 1
        have : ((y n).toNat : ℤ) = y n := Int.toNat_of_nonneg hn.le
        exact_mod_cast this.symm
      · simp only [hnA, h, if_false]; exact hflT A
    have hsum : ∀ᶠ n in atTop, ∑ A ∈ S, sg A * nA n A = m n := by
      filter_upwards [hypos] with n hn
      rw [← Finset.add_sum_erase S _ hA₀]
      have h1 : ∑ A ∈ S.erase A₀, sg A * (nA n A : ℤ) = ∑ A ∈ S.erase A₀, sg A * fl n A :=
        Finset.sum_congr rfl fun A hA => by simp only [hnA, (Finset.mem_erase.1 hA).1, if_false]
      have h2 : (nA n A₀ : ℤ) = y n := by simp only [hnA, if_true]; exact Int.toNat_of_nonneg hn.le
      rw [h1, h2]
      simp only [hy]
      rw [← mul_assoc, hsg2, one_mul]; ring
    refine ⟨nA, fun _ => sg, fun _ A => by simp only [hsg]; split_ifs <;> simp, hsum, ?_, hnAT, ?_⟩
    · intro A hA
      have := (hnAT A hA).const_mul (sg A : ℝ)
      rw [hsgR] at this
      refine this.congr fun n => ?_
      push_cast; ring
    · intro hs
      filter_upwards [hsum] with n hn
      rcases hs with hs | hs
      · have h1 : ∀ A ∈ S, sg A * (nA n A : ℤ) = nA n A := fun A hA => by simp [hsg, hs A hA]
        rw [Finset.sum_congr rfl h1] at hn
        push_cast
        rw [← hn, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      · have h1 : ∀ A ∈ S, sg A * (nA n A : ℤ) = -(nA n A : ℤ) := fun A hA => by
          rcases lt_or_eq_of_le (hs A hA) with h | h
          · simp [hsg, not_le.2 h]
          · have hne : A ≠ A₀ := fun e => hr0 (e ▸ h)
            simp [hnA, hne, hfl, h]
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib] at hn
        push_cast
        rw [← hn, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
#print axioms exists_counts
end FH
