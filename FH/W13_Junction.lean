/-
FH.W13_Junction. The exact jet identity that group A of H.13 (modules W13_*, W13L_*) (W13_, W13L_) will consume from the modules W14_*.

STATUS: DEFINITIONS OF PROPOSITIONS ONLY. NOTHING HERE IS PROVED. `JetExact` IS INPUT and must be carried as an explicit
hypothesis until a theorem with exactly that type is named in a W14_ file.

`listJ` is the jet of one list of `FH.C.Zrep`: the scalar weight is replaced by the probed weight `wholeJ`, the potential and
the coefficients by their jets at stage N, at zero source. For the empty list it is `Interface.effJ`, literally up to
the integral over a point; the W13_ side proves this and does not ask for it.

`JetExact` is the identity at GIVEN data. It is false for unrelated (ρ,τ) and O: the producer must state under which
tie of (ρ,τ) to O (rate of the ordinary letters, and the matrix entries of all letters of a vertex) it holds. The
consumer uses it for the slopes cut to finitely many bins (`Q84.Need.cutO`, `cutV`, `cutM`), hence the tie must be stable
under multiplication by an indicator of the time, s on the history side and s / D.τ on the operator side. It is also
used with T replaced by U x T, all readouts u together; there is nothing special in that case.
No bound and no convergence is asked: the consumer proves them in the norm.
-/
import FH.W13_Interface
import FH.Q84_NeedA
open MeasureTheory
noncomputable section
namespace FH.W13.Junction
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.V84Z

variable {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

abbrev famN (N : ℕ) := (stage c R₀ (init b ε P hor d J c.κ) N).2
abbrev famJN (N : ℕ) := (torus b ε P hor d J c.κ r ρ τ c R₀ N 0).fam

/-- marks of a list -/
def marksOf (N : ℕ) {n : ℕ} (A : Fin n → (famN b ε P hor d J c R₀ N).ι)
    (θ : ∀ i, ((famN b ε P hor d J c R₀ N).lab (A i)).Θ) : ML (pmC d J P hor) :=
  Finset.univ.biUnion fun i => ((famN b ε P hor d J c R₀ N).lab (A i)).marks (θ i).1

/-- the integrand of one list -/
def listF (N : ℕ) {n : ℕ} (A : Fin n → (famN b ε P hor d J c R₀ N).ι)
    (θ : ∀ i, ((famN b ε P hor d J c R₀ N).lab (A i)).Θ) (γ : HB d J) : Jet (Coord T (Pl d) E) :=
  Interface.wholeJ d J r ρ γ *
    expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ (marksOf b ε P hor d J c R₀ N A θ)) *
    ∏ i, ((famJN b ε P hor d J c R₀ r ρ τ N).lab (A i)).val γ (marksOf b ε P hor d J c R₀ N A θ) (θ i).1 (θ i).2

/-- the jet of one list -/
def listJ (N : ℕ) {n : ℕ} (A : Fin n → (famN b ε P hor d J c R₀ N).ι) : Jet (Coord T (Pl d) E) :=
  if Pairwise fun i j => Disjoint ((famN b ε P hor d J c R₀ N).lab (A i)).S ((famN b ε P hor d J c R₀ N).lab (A j)).S then
    intJ (Measure.pi fun i => ((famN b ε P hor d J c R₀ N).lab (A i)).π) fun θ =>
      intJ (muB P J 0 (marksOf b ε P hor d J c R₀ N A θ)) (listF b ε P hor d J c R₀ r ρ τ N A θ)
  else 0

/-- the sum over the lists of length n -/
def lenJ (N n : ℕ) : Jet (Coord T (Pl d) E) :=
  Jet.base ((n.factorial : ℂ)⁻¹) * sumJ fun A : Fin n → (famN b ε P hor d J c R₀ N).ι => listJ b ε P hor d J c R₀ r ρ τ N A

/-- all lists -/
def allJ (N : ℕ) : Jet (Coord T (Pl d) E) := sumJ fun n => lenJ b ε P hor d J c R₀ r ρ τ N n

/-- INPUT. The jet version of `FH.PF.CN.C_5_all` with `FH.PE.exact_allC` at zero source: the exact jet of the doubled
trace with sampled densities is the sum over all lists at stage N. -/
def JetExact (N : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : Prop :=
  zex (model D ε μ d J u O) = allJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N

end FH.W13.Junction
