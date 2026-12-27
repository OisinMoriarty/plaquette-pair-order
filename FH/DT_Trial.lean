/-
The simultaneous hypotheses for one direction and placement lattice in D.10.3.
-/
import FH.DT_Moment
import FH.DT_Conc
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop}

structure Trial (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (cp C' M a : ℝ) (u : V3_D) (o : Site) (R C η : ℝ) : Prop where
  ms : MeasT Φ m
  tail : ZperF P Φ m ((a*M) • u) (FH.ind fun h => ¬ Ev10 P cp C' M a m u h) ≤
    er η * Zper P Φ m ((a*M) • u)
  moments : Moments P Φ m hm ((a*M) • u) o (R * (a^2 * (m : ℝ)^3)) C

theorem trials {cp C' M : ℝ} (hc : 0 < cp)
    (tail : TailLaw A G14 P₀ c Ψ cp C') (ms : Meas10 A G14 P₀ c Ψ)
    (d9 : D9 A G14 P₀ c O Ψ) (hM : 0 < M) :
    ∃ R > 0, ∃ C : ℝ, ∀ N (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) → ∀ η > 0, ∀ κ > 0, ∃ d₀ : ℝ,
      ∀ S D m a, (H : Set10 A G14 P₀ c S D κ m a) → d₀ ≤ m → ∀ k o, O o →
        Trial S.P (Ψ S) m H.pos cp C' M a (u k) o R C η := by
  obtain ⟨C₁,h9⟩ := d9
  let R := |C₁| * M^2 + 1
  have R0 : 0 < R := by unfold R; positivity
  obtain ⟨C,d₁,d9⟩ := h9 R
  obtain ⟨m₀,me⟩ := ms
  refine ⟨R,R0,C,fun N u hu η hη κ hκ => ?_⟩
  let e := min 1 (cp / 8 * M^2)
  have e0 : 0 < e := by unfold e; positivity
  obtain ⟨d₂,h₂⟩ := fit10 (A := A) (G14 := G14) (P₀ := P₀) (c := c) hκ
    (show 0 < min 1 ((1/2) / M) by positivity) e0 1 (-Real.log η)
  obtain ⟨d₃,h₃⟩ := tail M hM N u hu κ hκ
  refine ⟨max d₁ (max d₂ (max d₃ m₀)),fun S D m a H hd k o ho => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨m1,m2,m3,m4⟩ := hd
  obtain ⟨a0,al,ar,ae⟩ := h₂ _ _ _ _ H m2
  have ht := h₃ _ _ _ _ H m3 k
  set T := a^2 * (m : ℝ)^3
  have T0 : 0 ≤ T := by unfold T; positivity
  refine ⟨me _ _ _ _ _ H (by exact_mod_cast m4), ?_, ?_⟩
  · refine ht.tail.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
    · refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_log hη).le
      have h := ae.trans (mul_le_mul_of_nonneg_right (min_le_right 1 _) T0)
      linarith
  · have a1 : a ≤ 1 := al.trans (min_le_left _ _)
    have aM : a*M ≤ 1/2 := (le_div_iff₀ hM).1 (al.trans (min_le_right _ _))
    refine d9 S D H.ok H.prior H.tori m H.pos H.dvd m1 H.le _ (by rw [unit_scale a0 hM (hu k)]; exact aM)
      _ ?_ ?_ ?_ _ ho
    · have r := ar.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) T0).trans_eq (one_mul _))
      rw [sq_smul,hu,mul_one]
      have b := mul_le_mul_of_nonneg_right (le_abs_self C₁) (show 0 ≤ M^2*T by positivity)
      change C₁ * (a*M)^2 * (m : ℝ)^3 + _ ≤ R * T
      unfold R
      unfold T at b r ⊢
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ R0.le
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0.le a1)
    · refine low_iff.2 ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (low_iff.1 ht.gain))
      exact (sub_le_self _ (mul_nonneg R0.le T0)).trans (le_add_of_nonneg_right (by positivity))
end FH.DT
#print axioms FH.DT.trials

