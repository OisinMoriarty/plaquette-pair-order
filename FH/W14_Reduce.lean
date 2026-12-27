/-
FH.W14_Reduce. `Junction.JetExact` for tied data, reduced to two statements. BOTH ARE INPUT; nothing here proves JetExact.

`Data`: the hypotheses under which the identity is asked. `Stage0`: the sum over lists at stage 0 is the exact jet (path
expansion with probes). `Indep`: the sum over lists does not depend on the stage (jet form of `CN.C_5_all`).
`exact_iff`: given `Indep`, JetExact at stage N is JetExact at stage 0. `data_cut`: `Data` passes to time bins.
-/
import FH.W14_Tied
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.W14.Reduce
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.V84Z FH.W13 FH.W13.Junction

variable {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)

structure Data (B : ℝ) : Prop where
  good : D.Good
  eps : 0 < ε
  even : Even d
  four : 4 ≤ d
  tau : P.τ = D.τ
  mu : P.μ = μ
  tied : Tied b ε P hor d O ρ τ
  ord : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B
  ordm : ∀ a e, Measurable fun s => ρ s a e
  vert : ∀ s v, ∑ e, ‖τ s v e‖ ≤ B * (1 + (v.1.deg : ℝ))
  vertm : ∀ v e, Measurable fun s => τ s v e
  op : ∀ e i j, Measurable (fun r => O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖O r e i j‖ ≤ C

/-- INPUT: path expansion with probes -/
def Stage0 : Prop := ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), JetExact b ε μ P hor d J c R₀ ρ τ 0 u hu O

/-- INPUT: the sum over the lists is the same at the stages 0 and N -/
def Indep (N : ℕ) : Prop := ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
  allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N = allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ 0

variable {b ε μ P hor d J c R₀ ρ τ O}
theorem exact_iff {N : ℕ} (h : Indep b ε P hor d J (T := T) c R₀ ρ τ N) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    JetExact b ε μ P hor d J c R₀ ρ τ N u hu O ↔ JetExact b ε μ P hor d J c R₀ ρ τ 0 u hu O := by
  unfold JetExact; rw [h u hu]

/-- CONDITIONAL on the two open statements -/
theorem exact_of {N : ℕ} (h0 : Stage0 b ε μ P hor d J (T := T) c R₀ ρ τ O) (h : Indep b ε P hor d J (T := T) c R₀ ρ τ N)
    (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : JetExact b ε μ P hor d J c R₀ ρ τ N u hu O := (exact_iff h u hu).2 (h0 u hu)

/-- disjoint measurable bins -/
theorem data_cut {B : ℝ} (h : Data b ε μ P hor d ρ τ O B) {m : ℕ} {I : Fin m → Set ℝ} (hI : FH.Q84.Need.Bins J m I) :
    Data b ε μ P hor d (FH.Q84.Need.cutO d ρ I) (FH.Q84.Need.cutV b ε hor d τ I) (FH.Q84.Need.cutM d O D I) B := by
  have key : ∀ (s : ℝ) (f : E → ℂ) (C : ℝ), ∑ e, ‖f e‖ ≤ C → ∑ e : Fin m × E, ‖if s ∈ I e.1 then f e.2 else 0‖ ≤ C := fun s f C hf => by
    have C0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hf
    rw [Fintype.sum_prod_type]
    by_cases k : ∃ i, s ∈ I i
    · obtain ⟨i, hi⟩ := k
      rw [Finset.sum_eq_single i]
      · simpa [hi] using hf
      · intro j _ hj
        have : s ∉ I j := fun hs => Set.disjoint_left.1 (hI.disj j i hj) hs hi
        simp [this]
      · exact fun h => absurd (Finset.mem_univ _) h
    · push_neg at k; simpa [k] using C0
  refine ⟨h.good, h.eps, h.even, h.four, h.tau, h.mu, tied_cut h.good h.tied I, fun s a => key s _ _ (h.ord s a), fun a e => ?_,
    fun s v => key s _ _ (h.vert s v), fun v e => ?_, fun e i j => ?_⟩
  · exact Measurable.ite (hI.meas e.1) (h.ordm a e.2) measurable_const
  · exact Measurable.ite (hI.meas e.1) (h.vertm v e.2) measurable_const
  · obtain ⟨hm, C, hC⟩ := h.op e.2 i j
    have e1 : (fun r => FH.Q84.Need.cutM d O D I r e i j) = fun r => if r / D.τ ∈ I e.1 then O r e.2 i j else 0 := by
      funext r; unfold FH.Q84.Need.cutM; split_ifs <;> rfl
    have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨by rw [e1]; exact Measurable.ite ((measurable_id.div_const _) (hI.meas e.1)) hm measurable_const, C, fun r => ?_⟩
    rw [show FH.Q84.Need.cutM d O D I r e i j = if r / D.τ ∈ I e.1 then O r e.2 i j else 0 from congrFun e1 r]
    split_ifs
    · exact hC r
    · simpa using C0

/-- **the a-probe satisfies all of `Data`** -/
theorem data_a (hD : D.Good) (h0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) :
    Data b ε μ P hor d (fun _ a i => Complex.I * ((coupA b ε hor d (by omega : 2 ≤ d)).u a i : ℂ))
      (fun _ v i => Complex.I * ((coupA b ε hor d (by omega : 2 ≤ d)).w v i : ℂ)) (fun _ (i : Link d) => Je D.bF i) 2 := by
  refine ⟨hD, h0, ev, h4, hτ, hμ, tied_a b ε P hor d hD hτ _, fun _ a => ?_, fun _ _ => measurable_const, fun _ v => ?_, fun _ _ => measurable_const,
    fun e i j => ⟨measurable_const, _, fun _ => le_rfl⟩⟩
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have on : ∑ i : Link d, FH.C86Q.onLink i a ≤ 1 := by
      rcases a with ⟨⟨x,h,p,q,p',q'⟩ | ⟨x,p,p'⟩, m⟩ | p
      · change ∑ i : Link d, (if i = ((vP d).symm (PA.tp d x), !h) then (1:ℝ) else 0) ≤ 1
        rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
      · change ∑ i : Link d, (0:ℝ) ≤ 1; simp
      · change ∑ i : Link d, (0:ℝ) ≤ 1; simp
    calc _ ≤ ∑ i, 2 * FH.C86Q.onLink i a := Finset.sum_le_sum fun i _ => (coupA b ε hor d (by omega : 2 ≤ d)).u_le a i
      _ ≤ 2 := by rw [← Finset.mul_sum]; linarith
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (coupA b ε hor d (by omega : 2 ≤ d)).w_le v

#print axioms exact_of
#print axioms data_cut
#print axioms data_a
end FH.W14.Reduce
