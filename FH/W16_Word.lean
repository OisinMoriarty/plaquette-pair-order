/-
FH.W16_Word. The word expansion of FH.W16_Meet, abstract part (no path model). DEFINITIONS ONLY.
`-Y` = -diag a + Σ_i w0 i • M i, operator probes O(s) e = Σ_i c s i e • M i, sampled densities diag (N x). See FH.W16_Meet.
-/
import FH.C86Z_Events
import FH.AR_Marked
open MeasureTheory Matrix FH.AR FH.C86Z FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical

section words
variable {K ι X T E : Type} [Fintype K] [Fintype X] [Fintype T] [Fintype E]
/-- end of the j-th interval -/
def tR (β : ℝ) {n : ℕ} (u : Fin n → ℝ) (j : Fin (n+1)) : ℝ := if h : (j:ℕ) < n then u ⟨j, h⟩ else β
/-- start of the j-th interval -/
def tL {n : ℕ} (u : Fin n → ℝ) (j : Fin (n+1)) : ℝ := if h : 0 < (j:ℕ) then u ⟨j - 1, by have := j.2; omega⟩ else 0
/-- number of events up to time s, as an index of the state path -/
def cnt {n : ℕ} (u : Fin n → ℝ) (s : ℝ) : Fin (n+1) := ⟨Nt u s, by
  unfold Nt; exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)⟩
/-- first letter = earliest time -/
def wmat (β : ℝ) (a : K → ℝ) (M : ι → Matrix K K ℂ) {n : ℕ} (l : Fin n → ι) (u : Fin n → ℝ) (γ : Fin (n+1) → K) : ℂ :=
  Complex.exp (-((∑ j, (tR β u j - tL u j) * a (γ j) : ℝ) : ℂ)) * ∏ j : Fin n, M (l j) (γ j.succ) (γ j.castSucc)
def wordF (β : ℝ) (a : K → ℝ) (M : ι → Matrix K K ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → K → ℝ) (r : T → ℝ)
    {n : ℕ} (l : Fin n → ι) (u : Fin n → ℝ) (γ : Fin (n+1) → K) : Jet (Coord T X E) :=
  Jet.base (wmat β a M l u γ) * ((∏ j, eventJ (w0 (l j)) (c (u j) (l j)) 0) * FH.C86Z.weight (exposure fun t x => (N x (γ (cnt u (r t))) : ℂ)) 0)
/-- **the word expansion** -/
def wordJ (β : ℝ) (a : K → ℝ) (M : ι → Matrix K K ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → K → ℝ) (r : T → ℝ) : Jet (Coord T X E) :=
  fun s => ∑' n : ℕ, ∑' l : Fin n → ι, ∫ u in Simp n β, ∑ γ : Fin (n+1) → K, if γ 0 = γ (Fin.last n) then wordF β a M w0 c N r l u γ s else 0
end words

end FH.W16
