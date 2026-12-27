/-
FH.U_G10: the derivations of FH.GR_10 for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_G9
import FH.GR_10
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG FHG.Fin
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- `G_10` with the slope in `I_L` -/
def G_10L (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  C25 rk (prm M F { q with ε := ε } μ m) ⊤ 0 Fld.zero (Pref M F { q with ε := ε } μ L) q.r₀ (topR F q L) q.Λ 1 L J
/-- NAMED. Step 1 (cutting, gluing, the reversed slab) for the actual slab function `F(u)`, and Steps 2, 3 with this same `F(u)` for every graph and flag
family; `W` the weighted integral. (One assumption: Steps 2, 3 for an arbitrary function with the properties of `Slab` would be false for large `𝖩`.) Constants before `ε` and `L`; they may depend on `q` and on `c` of F.19 -/
def Rules10 (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ C > 0, ∃ c0 > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  let P := prm M F { q with ε := ε } μ m
  let Φ := Pref M F { q with ε := ε } μ L
  ∃ Fu, Slab (fun J => Zper P 0 Fld.zero Φ L J) L C Fu ∧ ∀ (G : Graph) (Fl : List Flag), GraphOkT L J G → FlagsOkT q.r₀ (topR F q L) L J Fl →
    Nonempty (States Fu (Zper P 0 Fld.zero Φ L J).toReal P.p (L : ℝ) ((L : ℝ) ^ (3 - 2 * F.γ)) ((L : ℝ) ^ (2 + F.σ)) C c0 L J
      (er (Real.exp (-(q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum))) *
        ZT P 0 Fld.zero Φ L J G (fun h => (Fl.map fun F => F.probR P ⊤ (h.rec' rk)).prod)))
set_option maxHeartbeats 1000000 in
/-- **Theorem G.10** -/
theorem G10_of (h9 : G_9 rk M) (hr : Rules10 rk M) : G_10L rk M := by
  obtain ⟨C9, hC9, h9⟩ := h9
  intro F hF hτ s₀
  obtain ⟨CK, hCK, t9, h9⟩ := h9 F hF hτ s₀
  obtain ⟨d9, h9⟩ := h9 1 one_pos 0
  obtain ⟨tr, hr⟩ := hr F hF hτ s₀
  have Cp1 := hF.cp
  have g1 := hF.glt; have g0 := hF.gpos
  have σ0 : 0 < F.σ := hF.x.g11.1
  have σg : 50 * F.σ < 1 - 2 * F.γ := hF.x.g11.2.1
  have ξ0 : 0 < F.ξ := (exps9 hF.ok).2.1
  refine ⟨t9.sup tr, fun b1 hb hb0 q c hc => ?_⟩
  obtain ⟨C, hC, c0, hc0, Lr, hr⟩ := hr b1 hb hb0 q c hc
  obtain ⟨C1, hC1e⟩ : ∃ C1, C1 = C := ⟨_, rfl⟩
  have hC1 : 0 < C1 := hC1e ▸ hC
  set K := 3 * C1 + 12 + C9 * F.Cp with hK
  have K0 : 0 < K := by positivity
  -- large `L`
  have ks : F.κs / F.ξ < 1 := by have := hF.g2; have e : 4 * F.κs / F.ξ = 4 * (F.κs / F.ξ) := by ring
                                 have : 0 < F.κs / F.ξ := div_pos (exps9 hF.ok).1 ξ0
                                 linarith
  have e1 := small_pow ks CK (show (0 : ℝ) < 1 / 2 by norm_num)
  have e2 := small_pow (show 2 + F.σ < 3 - 2 * F.γ by linarith) (C + 9 * K) (show 0 < c0 / 2 by positivity)
  have e3 := small_pow (show (1 : ℝ) < 3 - 2 * F.γ by linarith) 3 (show 0 < c0 / 2 by positivity)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 ((e1.and e2).and e3)
  refine ⟨max (max d9 Lr) (max ⌈L1⌉₊ 4), fun ε he μ m L J hL hE hJ J0 hI hS hN hF19 G Fl gk fk => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨l1, l3⟩, l4, l5⟩ := hL
  obtain ⟨⟨a1, a2⟩, a3⟩ := hL1 L ((Nat.le_ceil _).trans (by exact_mod_cast l4))
  rw [Real.rpow_one] at a1 a3
  have L4 : (4 : ℝ) ≤ L := by exact_mod_cast l5
  set q' : Par := { q with ε := ε } with hq'
  set P := prm M F q' μ m with hP
  set Φ := Pref M F q' μ L with hΦ
  obtain ⟨Fu, S, St⟩ := hr ε he.right μ m L J l3 hE hJ J0 hI hS hN hF19
  rw [← hC1e] at S
  obtain ⟨pL, g21, g22⟩ := step1 hC1 (by omega) S
  obtain ⟨St⟩ := St G Fl gk fk
  -- `J = 2u`
  obtain ⟨k, hk⟩ := hJ
  have k1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | h; · omega
                        · exact h
  have u1 : 1 ≤ L * k := Nat.mul_pos (by omega) k1
  have Je : J = 2 * (L * k) := by rw [hk]; ring
  have Z2 := g22 (L * k) u1
  rw [← Je] at Z2
  have ZT : Zper P 0 Fld.zero Φ L J ≠ ⊤ := S.fin J J0
  have Z3 := (ENNReal.ofReal_le_iff_le_toReal ZT).1 Z2
  have Zpos : 0 < (Zper P 0 Fld.zero Φ L J).toReal := (Real.exp_pos _).trans_le Z3
  -- (G23)
  have H9 : Hyp9 rk M F q' s₀ CK μ m L L := ⟨⟨hE, hE, le_rfl, by nlinarith⟩, hI, hS, hN.mono (by linarith)⟩
  have d := (abs_le.1 (h9 q' he.left μ m L L l1 H9).2.2).1
  have zz : Zp M F q' μ m L L 0 = Zper P 0 Fld.zero Φ L L := rfl
  rw [zz] at d
  have ZL : Real.log (Zper P 0 Fld.zero Φ L L).toReal ≤ Fu L + C1 * (L : ℝ) ^ 2 := by
    obtain ⟨j, hj⟩ := hE
    have hj1 : 1 ≤ j := by omega
    have p := g22 j hj1
    rw [show 2 * j = L by omega] at p
    have p2 := (Real.exp_pos _).trans_le ((ENNReal.ofReal_le_iff_le_toReal (S.fin L (by omega))).1 p)
    have o := ENNReal.toReal_mono ENNReal.ofReal_ne_top S.opn
    have eo : (er (Real.exp (Fu L + C1 * (L : ℝ) ^ 2))).toReal = Real.exp (Fu L + C1 * (L : ℝ) ^ 2) := ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [eo] at o
    have := Real.log_le_log p2 o
    rwa [Real.log_exp] at this
  have gL := (g21 L (by omega)).2
  have tv : tvol L L = (L : ℝ) ^ 3 := by unfold tvol; ring
  rw [tv] at d
  have g23 : P.p * (L : ℝ) ^ 2 ≤ pL + K * L := by
    have L0 : (0 : ℝ) < L := by linarith
    have : (P.p * (L : ℝ) ^ 2) * L ≤ (pL + K * L) * L := by
      have e : (P.p * (L : ℝ) ^ 2) * L = P.p * (L : ℝ) ^ 3 := by ring
      rw [e]
      have cp : 0 ≤ C1 * (L : ℝ) ^ 2 := by positivity
      have : (pL + K * L) * L = L * pL + (3 * C1 + 12) * (L : ℝ) ^ 2 + C9 * F.Cp * (L : ℝ) ^ 2 := by rw [hK]; ring
      nlinarith [sq_nonneg (L : ℝ)]
    exact le_of_mul_le_mul_right this L0
  have L2n : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have CC : 0 ≤ C9 * F.Cp := by positivity
  have fin := steps34 (K := K) (pL := pL) St Zpos K0.le
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith))
    (fun u hu => (g21 u hu).2.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) L2n) _))
    (by
      have := Real.log_le_log (Real.exp_pos _) Z3
      rw [Real.log_exp] at this
      refine le_trans ?_ this
      have := mul_le_mul_of_nonneg_right (show 3 * C1 + 12 ≤ K by rw [hK]; linarith) L2n
      linarith)
    g23 a2 (by linarith)
  -- undo the weights
  set X := q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum with hX
  have eZ : er (Zper P 0 Fld.zero Φ L J).toReal = Zper P 0 Fld.zero Φ L J := ENNReal.ofReal_toReal ZT
  rw [eZ] at fin
  have := mul_le_mul_left' fin (er (Real.exp X))
  rwa [← mul_assoc, er_exp_add, add_neg_cancel, Real.exp_zero, show er 1 = 1 from ENNReal.ofReal_one, one_mul] at this

end FHGR.U
#print axioms FHGR.U.G10_of
