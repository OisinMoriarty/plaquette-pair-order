/-
FH.DT_D11. Extraction of the repeatable cell from a comparison of torus and cut-box potentials at order m² (D.0 and Lemma B.7(1)). All offsets of the placement lattice are allowed.
-/
import FH.DT_Size
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

def CutPot (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ, ∀ S D κ m a, (hs : Set10 A G14 P₀ c S D κ m a) → m₀ ≤ m →
    ∀ y : Site × ℝ, 0 ≤ y.2 → y.2 < m → ∀ h, RegT m y h →
      Ψ S m ⟨h.1, h.timed m⟩ ≤ PhiDel S.Φ (cutBox m hs.pos y) (boxH m y h) + C * (m : ℝ) ^ 2

theorem size_amp {S : State} {D κ a : ℝ} {m : ℕ} (hκ : 0 < κ) (hs : Set10 A G14 P₀ c S D κ m a) :
    0 < a ∧ κ ^ 2 * (m : ℝ) ^ (2 + 20 * P₀.σ) ≤ a ^ 2 * (m : ℝ) ^ 3 ∧ a ^ 2 * (m : ℝ) ^ 3 ≤ κ⁻¹ ^ 2 * (m : ℝ) ^ 3 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hs.pos
  have m0 : (0 : ℝ) < m := zero_lt_one.trans_le m1
  have l : 0 < κ * (m : ℝ) ^ (-γp S.P) := by positivity
  have h : 0 < a := l.trans_le hs.amp.1
  refine ⟨h, ?_, ?_⟩
  · have l' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l.le hs.amp.1 2) (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)
    rw [mul_pow, mul_assoc, γp, hs.ok.same.σ, amp_sq m0] at l'
    exact l'
  · have E := hs.ok.exp
    have gn : -γp S.P ≤ 0 := by unfold γp; linarith [E.s1,E.θpos,E.θγ,E.σpos]
    have u : a ≤ κ⁻¹ := hs.amp.2.trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos m1 gn))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le u 2) (by positivity)

theorem size_slope {S : State} {D κ a : ℝ} {m k : ℕ} (hs : Set10 A G14 P₀ c S D κ m a) (b : (k : ℝ) ≤ (m : ℝ) ^ 6) :
    S.P.τ * |S.P.μ| * (4 * (m : ℝ) ^ 2 * (k * ((m : ℝ) ^ 6)⁻¹)) ≤ 4 * P₀.τ * |c.cμ| * (m : ℝ) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hs.pos
  have e0 := hs.ok.eps
  have e1 := hs.ok.pot.small
  have t := P₀.hτ
  have μ : |S.P.μ| ≤ |c.cμ| := hs.ok.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) e0).trans (mul_le_of_le_one_right (abs_nonneg _) e1))
  have b' : k * ((m : ℝ) ^ 6)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]; exact b
  rw [hs.ok.same.τ]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left μ t.le) (mul_le_of_le_one_right (by positivity) b') (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Lemma D.11**, all offsets, given the comparison of log weights due to changing the potential. -/
theorem d11_cp_local (O : Site → Prop) (cpot : CutPot A G14 P₀ c Ψ)
    (mpt : ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → MeasT (Ψ S) m) : D_11O A G14 P₀ c O Ψ := by
  intro CH _ cp C' M₀ u _ κ hκ ε hε
  obtain ⟨C,hC,m₀,hp⟩ := cpot
  obtain ⟨m₁,mp⟩ := mpt
  by_cases hx : ∃ S D m a, Set10 A G14 P₀ c S D κ m a
  swap; · exact ⟨0, fun S D m a hs => absurd ⟨S,D,m,a,hs⟩ hx⟩
  have hσ : 0 < P₀.σ ∧ 50 * P₀.σ < 1 := by
    obtain ⟨S,D,m,a,hs⟩ := hx
    have E := hs.ok.exp
    rw [← hs.ok.same.σ]
    exact ⟨E.σpos, by linarith [E.s1,E.θpos,E.θγ]⟩
  have hτ := P₀.hτ
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 (size_aux hσ.1 hσ.2 hτ hκ hε
    (by positivity : 0 ≤ (2 * (P₀.K : ℝ) ^ 2) ^ (-(4 * P₀.σ))) (by positivity : 0 ≤ C + 4 * P₀.τ * |c.cμ|))
  refine ⟨max d₀ (max m₀ m₁ : ℕ), fun S D m a hs hm o₀ ho i hi j hj t h0 h1 hl => ?_⟩
  obtain ⟨h3,h45⟩ := max_le_iff.1 hm
  obtain ⟨h4,h5⟩ := max_le_iff.1 (show max m₀ m₁ ≤ m by exact_mod_cast h45)
  obtain ⟨ap,al,au⟩ := size_amp hκ hs
  have H := (hd₀ _ h3).2 _ al au
  let K₂ := 4 * P₀.τ * |c.cμ| * (m : ℝ) ^ 2
  have N : Num S m a ε K₂ := by
    constructor
    · rw [hs.ok.same.σ, hs.ok.same.K]
      exact fun k ck => (H k ck).1
    · rw [hs.ok.same.σ]
      exact fun k ck => size_slope hs (H k ck).2.2
  refine one hs.pos hs.dvd hs.ok.pot hs.ok.meas (mp S D κ m a hs h5) ap hε h0 h1 N
    (hp S D κ m a hs h4 _ h0 h1) ?_ hl
  unfold K₂
  rw [hs.ok.same.σ, hs.ok.same.τ, ← add_mul]
  exact fun k ck => (H k ck).2.1
/-- Specialization to a torus potential measurable at every size. -/
theorem d11_cp (O : Site → Prop) (cpot : CutPot A G14 P₀ c Ψ)
    (mp : ∀ S, SOk P₀ c S → ∀ m, MeasT (Ψ S) m) : D_11O A G14 P₀ c O Ψ :=
  d11_cp_local O cpot ⟨0,fun S _ _ m _ h _ => mp S h.ok m⟩
end FH.DT
#print axioms FH.DT.d11_cp
