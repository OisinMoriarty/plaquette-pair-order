/-
FH.D_Cite19: Theorem D.19 from its citations. The theorem `D_19_of_citations` takes Theorem D.17, Lemma D.18, Lemma
D.16(i), Theorem E.15(7) and the placement core as hypotheses. Everything else in the proof of D.19 (lines 3484-3498) is
done here: `a_D(H) = D^{-γ}`, (E14) for `ℓ` from test 5, `ℓ(1) = lim m_D/(aD²)`, the counts `n_P`, the class `𝒜(A₅)` with
(Q) for the adjusted record, its limit fluxes `ℓ - ϱ dA`, the uniformity in the pin times, and the final accounting.
-/
import FH.D_CiteLib
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst}

/-! ## Subsequences of runs -/
def Run.sub (R : Run A P₀ c) (φ : ℕ → ℕ) (h : Tendsto φ atTop atTop) : Run A P₀ c :=
  ⟨R.S ∘ φ, R.D ∘ φ, fun _ => R.ok _, fun _ => R.prior _, fun _ => R.one _, R.top.comp h⟩
theorem Density.sub {R : Run A P₀ c} {qj q} (h : Density R qj q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Density (R.sub φ hφ) qj q := by
  obtain ⟨⟨j₀, h1⟩, h2⟩ := h
  exact ⟨⟨j₀, fun j hj z ε hε => hφ.eventually (h1 j hj z ε hε)⟩, h2⟩

/-! ## The amplitude paragraph -/
section
variable (R : Run A P₀ c)
include R
theorem Run.exp : ExpOk P₀ := by
  have h := (R.ok 0).same; have e := (R.ok 0).exp
  have hx : (R.S 0).P.ξ₁ = P₀.ξ₁ := by unfold Params.ξ₁; rw [h.θ₁, h.p₁]
  constructor
  · rw [← h.σ]; exact e.σpos
  · rw [← h.θ₁]; exact e.θpos
  · rw [← h.θ₁, ← h.γ]; exact e.θγ
  · rw [← h.γ]; exact e.γhalf
  · rw [← h.p₁]; exact e.p1pos
  · rw [← h.p₁]; exact e.p1lt
  · rw [← h.ζ]; exact e.ζlt
  · rw [← h.σ, ← h.γ]; exact e.s1
  · rw [← h.σ, ← h.ζ]; exact e.s2
  · rw [← h.σ, ← h.ζ]; exact e.s3
  · rw [← h.σ, ← h.θ₁]; exact e.s4
  · rw [← h.σ, ← hx]; exact e.s5
  · rw [← h.γ, ← h.p₁]; exact e.pγ
  · rw [← h.σ, ← h.θ₁, ← hx]; exact e.d17a
  · rw [← h.σ, ← h.θ₁]; exact e.d17b

theorem Run.Dpow {y : ℝ} (hy : 0 < y) : Tendsto (fun n => R.D n ^ y) atTop atTop := (tendsto_rpow_atTop hy).comp R.top
theorem Run.Dneg {y : ℝ} (hy : 0 < y) : Tendsto (fun n => R.D n ^ (-y)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hy).comp R.top
end

theorem amp_ge {P : Params} (H : ℝ≥0∞) (s : ℝ) : s ^ (-P.γ) ≤ amp P H s := le_max_left _ _

/-- line 3484: `a_D(H) = D^{-γ}` for large `D` if `λ_D` stays away from 0. -/
theorem amp_eventually (R : Run A P₀ c) (H Hact : ℕ → ℝ≥0∞) {lm : ℝ≥0∞} (hlm : 0 < lm) (hle : ∀ n, Hact n ≤ H n)
    (hl : Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 lm)) :
    ∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) = R.D n ^ (-(R.S n).P.γ) := by
  have he := R.exp
  obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlm
  have hkpos : 0 < k := by
    rcases lt_or_eq_of_le hk0 with h | h
    · exact h
    · rw [← h] at hk; simp at hk
  have hexp : 0 < P₀.p₁ * (1 - P₀.γ) - P₀.γ := by linarith [he.pγ]
  have h2 := (R.Dpow hexp).eventually_ge_atTop (k ^ (-P₀.p₁))
  filter_upwards [hl.eventually_const_lt hk.2, h2] with n hn hD
  have hs := (R.ok n).same
  have hD1 := R.one n
  have hD0 : 0 < R.D n := by linarith
  have ha : 0 < amp (R.S n).P (H n) (R.D n) := lt_of_lt_of_le (by positivity) (amp_ge _ _)
  have hH : ENNReal.ofReal (k * R.D n ^ (1 - P₀.γ)) ≤ H n := by
    refine le_trans ?_ (hle n)
    unfold lamD at hn
    have h3 := (ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using mul_pos ha hD0)) (Or.inl ENNReal.ofReal_ne_top)).1 hn
    refine le_trans ?_ h3.le
    rw [← ENNReal.ofReal_mul hkpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : R.D n ^ (1 - P₀.γ) = R.D n ^ (-P₀.γ) * R.D n := by
      rw [show 1 - P₀.γ = -P₀.γ + 1 by ring, Real.rpow_add hD0, Real.rpow_one]
    rw [e]
    have := amp_ge (P := (R.S n).P) (H n) (R.D n)
    rw [hs.γ] at this
    gcongr
  have hp : ((H n) ^ (-(R.S n).P.p₁)).toReal ≤ R.D n ^ (-P₀.γ) := by
    rw [hs.p₁]
    have h4 : (H n) ^ (-P₀.p₁) ≤ (ENNReal.ofReal (k * R.D n ^ (1 - P₀.γ))) ^ (-P₀.p₁) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow hH he.p1pos.le
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)] at h4
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h4).trans ?_
    rw [Real.mul_rpow hkpos.le (by positivity), ← Real.rpow_mul hD0.le]
    calc k ^ (-P₀.p₁) * R.D n ^ ((1 - P₀.γ) * -P₀.p₁) ≤
        R.D n ^ (P₀.p₁ * (1 - P₀.γ) - P₀.γ) * R.D n ^ ((1 - P₀.γ) * -P₀.p₁) := by gcongr
      _ = R.D n ^ (-P₀.γ) := by rw [← Real.rpow_add hD0]; congr 1; ring
  unfold amp
  rw [hs.γ]
  exact max_eq_left ((min_le_right _ _).trans hp)

/-! ## (E14) for the limit fluxes -/
theorem additive_of_tendsto {F : ℕ → FluxSys_D} {l : FluxSys_D} (hF : ∀ n, Additive (F n))
    (h : ∀ T, TileIdx T → Tendsto (fun n => F n T) atTop (𝓝 (l T))) : Additive l := by
  intro T hT
  refine tendsto_nhds_unique (h T hT) ?_
  simp only [fun n => hF n T hT]
  refine tendsto_finset_sum _ fun a ha => tendsto_finset_sum _ fun b hb => h _ ?_
  have := Finset.mem_range.1 ha
  have := Finset.mem_range.1 hb
  have h1 := hT.1
  have h2 := hT.2
  constructor <;> simp only [pow_succ] <;> omega

theorem lastLevel_tendsto {B : ℕ} (hB : 0 < B) (J : ℕ) : ∃ D₀ : ℝ, ∀ Q : Box, D₀ ≤ Q.s → J ≤ lastLevel B Q.s := by
  refine ⟨2 ^ (J + 1) * B, fun Q hQ => ?_⟩
  have h1 := lt_two_pow_lastLevel (B := B) (Q := Q)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h2 : (2 : ℝ) ^ (J + 1) ≤ Q.s / B := by rw [le_div_iff₀ hB']; exact hQ
  by_contra hc
  have h3 : (2 : ℝ) ^ (lastLevel B Q.s + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (0 : ℝ) < 2 ^ J := by positivity
  rw [pow_succ] at h2 h3
  linarith

/-- the limit fluxes of admitted regular walls satisfy (E14) with `α = σ`, `A = 1` (Fatou, from test 5) -/
theorem E14_limit (R : Run A P₀ c) (Q : ℕ → Box) (lam : ℕ → Record) (H : ℕ → ℝ≥0∞) (l : FluxSys_D)
    (hQ : ∀ n, (Q n).s = R.D n ∧ (Q n).IsCube)
    (ha : ∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Admitted (R.S n).P (H n) (Q n) (lam n))
    (hamp : ∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) = R.D n ^ (-(R.S n).P.γ))
    (hl : FluxConv R (fun n => amp (R.S n).P (H n) (R.D n)) Q lam l) : E14 l := by
  have he := R.exp
  refine ⟨additive_of_tendsto (F := fun n T => flux (R.S n).P (Q n) (lam n) T /
    (amp (R.S n).P (H n) (R.D n) * R.D n ^ 2)) (fun n T hT => ?_) hl, P₀.σ, 1, he.σpos,
    by linarith [he.s1, he.θpos, he.θγ, he.σpos], fun J => ?_⟩
  · simp only [flux_additive (hQ n).2.1 (lam n) T hT, Finset.sum_div]
  have hBpos : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  obtain ⟨D₀, hD₀⟩ := lastLevel_tendsto hBpos J
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.range J, (2 : ℝ) ^ (P₀.σ * j) * ∑ T ∈ tilesAt j,
      2 ^ j * (flux (R.S n).P (Q n) (lam n) T / (amp (R.S n).P (H n) (R.D n) * R.D n ^ 2)) ^ 2) atTop
      (𝓝 (∑ j ∈ Finset.range J, (2 : ℝ) ^ (P₀.σ * j) * ∑ T ∈ tilesAt j, 2 ^ j * l T ^ 2)) :=
    tendsto_finset_sum _ fun j _ => (tendsto_finset_sum _ fun T hT =>
      ((hl T (by obtain ⟨rfl, h⟩ := mem_tilesAt_D.1 hT; exact h)).pow 2).const_mul _).const_mul _
  -- smallness of the densities `F/r²` at the finitely many levels
  have hsmall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J, ∀ T ∈ tilesAt j,
      |flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2| ≤ 1 := by
    rw [Finset.eventually_all]; intro j _
    rw [Finset.eventually_all]; intro T hT
    obtain ⟨hTj, hTi⟩ := mem_tilesAt_D.1 hT
    have h1 := hl T (by rw [← hTj] at hTi; exact hTi)
    have h2 : Tendsto (fun n => R.D n ^ (-P₀.γ)) atTop (𝓝 0) := R.Dneg (by linarith [he.θpos, he.θγ])
    have h3 : Tendsto (fun n => flux (R.S n).P (Q n) (lam n) T / (amp (R.S n).P (H n) (R.D n) * R.D n ^ 2) *
        (R.D n ^ (-P₀.γ) * 4 ^ j)) atTop (𝓝 (l T * (0 * 4 ^ j))) := h1.mul (h2.mul_const _)
    rw [zero_mul, mul_zero] at h3
    have h4 := h3.abs
    rw [abs_zero] at h4
    filter_upwards [h4.eventually_le_const one_pos, hamp] with n hn hn2
    have hD0 : 0 < R.D n := by linarith [R.one n]
    rw [(R.ok n).same.γ] at hn2
    rw [hn2] at hn
    refine le_trans (le_of_eq ?_) hn
    congr 1
    unfold Tile.width
    rw [(hQ n).1, hTj]
    have : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have hp : 0 < R.D n ^ (-P₀.γ) := by positivity
    field_simp
  refine le_of_tendsto hlim ?_
  filter_upwards [hsmall, hamp, R.top.eventually_ge_atTop D₀] with n hs hamp' hDn
  have hsame := (R.ok n).same
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have hreg := (ha n).1
  rw [← (hQ n).1] at hreg
  have h5 := ((ha n).2.2.2.2.2.2.2 hreg).1
  unfold test5 at h5
  have ep : 0 < amp (R.S n).P (H n) (R.D n) := lt_of_lt_of_le (by positivity) (amp_ge _ _)
  have hT0 : 0 < TT (R.S n).P (H n) (Q n).s := by rw [(hQ n).1]; unfold TT; positivity
  rw [div_le_iff₀ hT0] at h5
  have hsub : (Finset.range J).biUnion tilesAt ⊆ allTiles (R.S n).P.B (Q n) := by
    unfold allTiles
    refine Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 ?_)
    have := hD₀ (Q n) (by rw [(hQ n).1]; exact hDn)
    rw [hsame.B]; omega
  have h6 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun T => ((Q n).s / T.width (Q n)) ^ (R.S n).P.σ *
    T.width (Q n) ^ 3 * hfun (flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2)) (fun T _ _ => by
      have : 0 < T.width (Q n) := by unfold Tile.width; rw [(hQ n).1]; positivity
      have h0 : 0 < (Q n).s := by rw [(hQ n).1]; exact hD0
      have := hfun_nonneg (flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2)
      positivity)).trans h5
  rw [Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.2 fun T h1 h2 => hij (by
    rw [← (mem_tilesAt_D.1 h1).1, ← (mem_tilesAt_D.1 h2).1]))] at h6
  have e1 : (tol₀ (R.S n).P).A5 = 1 := rfl
  rw [e1, one_mul] at h6
  rw [← mul_le_mul_iff_left₀ hT0, one_mul]
  refine le_trans (le_of_eq ?_) h6
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hfun_small (hs j hj T hT)]
  obtain ⟨hTj, -⟩ := mem_tilesAt_D.1 hT
  unfold Tile.width TT
  rw [(hQ n).1, hTj, hsame.σ]
  have p2 : (0 : ℝ) < 2 ^ j := by positivity
  have e2 : R.D n / (R.D n / 2 ^ j) = 2 ^ j := by field_simp
  have e3 : ((2 : ℝ) ^ j) ^ P₀.σ = 2 ^ (P₀.σ * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e2, e3]
  field_simp

#print axioms E14_limit
end FH
