/-
FH.W14_Final. The final form of `Junction.JetExact` for tied data. CONDITIONAL on two INPUT statements, `StageP` and `IndepP`.

Corrections against `W14_Reduce`, from the test of h13:
* `Reduce.Stage0` does not follow from `Data`: the path side needs `W16.NoPin` (no slope on a pin letter). It is a hypothesis of
  `StageP`; for the family a, z, l it is proved (`Q9.noPin`).
* `Reduce.Indep` does not follow from `Data`: `allJ` is an infinite sum, 0 if not summable. `IndepP` asks for `RQ.EarlierT`, a
  threshold for R₀, `cC2 P ≤ c.Cn` (the constant of (C2); in the definite prefix it follows from `CstB6`, as in `R6.inpC`), and `Phase`: each coordinate of the slopes is a constant times real numbers (`Ok5` and `Balg` need real
  coefficients at real fields).
`Reduce.Data`, `Stage0`, `Indep` are unchanged. All hypotheses pass to time bins, so the result is `JTie`.
-/
import FH.W14_Reduce
import FH.W16_Meet
import FH.W13L_Final
import FH.Q9_Pin
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Final
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.V84Z FH.W13 FH.W13.Junction FH.W14.Reduce FH.Q84.Need

variable {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {E : Type} [Fintype E]

/-- each coordinate is a constant times real slopes -/
def Phase (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∃ ζ : E → ℂ, (∀ s a e, ∃ x : ℝ, ρ s a e = ζ e * x) ∧ ∀ s v e, ∃ x : ℝ, τ s v e = ζ e * x

variable {b ε μ P hor d J} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}

theorem Phase.cut (h : Phase b ε hor d ρ τ) {m : ℕ} (I : Fin m → Set ℝ) : Phase b ε hor d (cutO d ρ I) (cutV b ε hor d τ I) := by
  obtain ⟨ζ,h1,h2⟩ := h
  refine ⟨fun e => ζ e.2,fun s a e => ?_,fun s v e => ?_⟩
  · obtain ⟨x,hx⟩ := h1 s a e.2
    unfold cutO; split_ifs
    · exact ⟨x,hx⟩
    · exact ⟨0,by simp⟩
  · obtain ⟨x,hx⟩ := h2 s v e.2
    unfold cutV; split_ifs
    · exact ⟨x,hx⟩
    · exact ⟨0,by simp⟩

theorem noPin_cut (h : FH.W16.NoPin b ε hor d τ) {m : ℕ} (I : Fin m → Set ℝ) : FH.W16.NoPin b ε hor d (cutV b ε hor d τ I) := fun s v e hv => by
  unfold cutV; split_ifs
  · exact h s v e.2 hv
  · rfl

/-- INPUT (W15_, W16_). `Reduce.Stage0` with the missing hypothesis -/
def StageP (D : Local) (c : Cst) (R₀ : ℝ) : Prop := ∀ (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
  (S E : Type) [Fintype S] [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (B : ℝ),
  Data b ε μ P hor d ρ τ O B → FH.W16.NoPin b ε hor d τ → Stage0 b ε μ P hor d J (T := S) c R₀ ρ τ O

/-- INPUT (W14_). `Reduce.Indep` with the missing hypotheses; the threshold R₁ depends on D, c, A only -/
def IndepP (D : Local) (c : Cst) (A R₁ : ℝ) : Prop := ∀ R₀, R₁ ≤ R₀ → ∀ (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
  (S E : Type) [Fintype S] [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (B : ℝ) (N : ℕ),
  Data b ε μ P hor d ρ τ O B → |P.μ| ≤ 1 → R6.cC2 P ≤ c.Cn → Phase b ε hor d ρ τ → RQ.EarlierT b ε P hor d J c R₀ A N →
    Indep b ε P hor d J (T := S) c R₀ ρ τ N

/-- one instance of the identity (the form used by `JWin`, for its own slopes and operators) -/
theorem jexact {c : Cst} {A R₁ R₀ : ℝ} (h0 : StageP D c R₀) (h1 : IndepP D c A R₁) (hR : R₁ ≤ R₀) {B : ℝ} {N : ℕ}
    (hd : Data b ε μ P hor d ρ τ O B) (hμ : |P.μ| ≤ 1) (hC : R6.cC2 P ≤ c.Cn) (hn : FH.W16.NoPin b ε hor d τ) (hp : Phase b ε hor d ρ τ)
    (he : RQ.EarlierT b ε P hor d J c R₀ A N) (S : Type) [Fintype S] (w : S → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J) :
    JetExact b ε μ P hor d J c R₀ ρ τ N w hw O :=
  exact_of (h0 b ε μ P hor d J S E ρ τ O B hd hn) (h1 R₀ hR b ε μ P hor d J S E ρ τ O B N hd hμ hC hp he) w hw

/-- **the final form**: `JTie`, from the two open statements. In W13L_Final: P.μ = μ is in `Data`, EarlierT is `Inputs.early` -/
theorem jtie {c : Cst} {A R₁ R₀ : ℝ} (h0 : StageP D c R₀) (h1 : IndepP D c A R₁) (hR : R₁ ≤ R₀) {B : ℝ} {N : ℕ}
    (hd : Data b ε μ P hor d ρ τ O B) (hμ : |P.μ| ≤ 1) (hC : R6.cC2 P ≤ c.Cn) (hn : FH.W16.NoPin b ε hor d τ) (hp : Phase b ε hor d ρ τ)
    (he : RQ.EarlierT b ε P hor d J c R₀ A N) : FH.W13.L.Phys.JTie b ε μ hor P d J c R₀ ρ τ N O := by
  intro S _ w hw
  refine ⟨exact_of (h0 b ε μ P hor d J S E ρ τ O B hd hn) (h1 R₀ hR b ε μ P hor d J S E ρ τ O B N hd hμ hC hp he) w hw, fun m I hI => ?_⟩
  exact exact_of (h0 b ε μ P hor d J S (Fin m × E) _ _ _ B (data_cut hd hI) (noPin_cut hn I))
    (h1 R₀ hR b ε μ P hor d J S (Fin m × E) _ _ _ B N (data_cut hd hI) hμ hC (hp.cut I) he) w hw

theorem phase3 (h₂ : 2 ≤ d) : Phase b ε hor d (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) := by
  refine ⟨fun e => FH.C86Q.phase e.1,fun s a e => ⟨_,rfl⟩,fun s v e => ?_⟩
  unfold FH.W17.ve3 FH.C86Z.Physical.factor
  split_ifs
  · exact ⟨0,by simp⟩
  · exact ⟨_,one_mul _⟩

/-- **the family a, z, l**: only the two open statements, `EarlierT` and the threshold remain -/
theorem jtie3 {c : Cst} {A R₁ R₀ : ℝ} (h0 : StageP D c R₀) (h1 : IndepP D c A R₁) (hR : R₁ ≤ R₀) {N : ℕ}
    (hD : D.Good) (e0 : 0 < ε) (ev : Even d) (h4 : 4 ≤ d) (hτ : P.τ = D.τ) (hμ : P.μ = μ) (m1 : |P.μ| ≤ 1) (hC : R6.cC2 P ≤ c.Cn) (h₂ : 2 ≤ d)
    (he : RQ.EarlierT b ε P hor d J c R₀ A N) :
    FH.W13.L.Phys.JTie b ε μ hor P d J c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N (fun _ => FH.W17.op3 b ε P hor d h₂) :=
  jtie h0 h1 hR (FH.W17.data3 hD e0 ev h4 hτ hμ h₂) m1 hC (FH.Q9.noPin h4 h₂) (phase3 h₂) he
#print axioms jexact
#print axioms jtie
#print axioms jtie3
end FH.W14.Final
