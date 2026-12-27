/-
An alternating word on a rectangle is fixed by its corner letter. The proof uses the two possible single letters and allows an empty rectangle.
-/
import FH.DT_ProbeJump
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

namespace Probe
open Classical FH.F4 FH.BR
variable {X ι : Type} [Fintype X] [DecidableEq X]
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
variable {r s t T : ℝ}

variable {R : Finset Site} {a b : ℝ} {P : Params} {Q : Box} {W : Word} {σ ρ : XR R} {x y : Site}
variable {E : Finset Site} {d : Bool} {A B C D : Letter} {u : Timed}

def choices (R : Finset Site) : Finset (XR R) :=
  Finset.univ.filter fun σ => Squares.frozen R (exw R σ)

theorem one_step (hw : Squares.frozen R W) {V : Word} (hv : Squares.frozen R V)
    (hx : x ∈ R) (hy : y ∈ R) (h : adjacent x y) (e : W x = V x) : W y = V y := by
  have s := hw.1 x hx
  have t := hw.1 y hy
  have v := hv.1 y hy
  have n := hw.2 x hx y hy h
  have n' := hv.2 x hx y hy h
  rw [← e] at n'
  generalize W x = a at *
  generalize W y = b at *
  generalize V y = c at *
  cases a <;> cases b <;> cases c <;> simp_all [Letter.single]

theorem propagate_equal (hw : Squares.frozen Q.sites W) {V : Word} (hv : Squares.frozen Q.sites V)
    (e : W (Q.x1,Q.x2) = V (Q.x1,Q.x2)) :
    ∀ n : ℕ, ∀ x ∈ Q.sites, x.1 - Q.x1 + (x.2 - Q.x2) ≤ n → W x = V x := by
  intro n
  induction n with
  | zero =>
    rintro ⟨i,j⟩ h hx
    simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at h
    dsimp at hx
    have a : i = Q.x1 := by omega
    have b : j = Q.x2 := by omega
    exact a.symm ▸ b.symm ▸ e
  | succ n ih =>
    rintro ⟨i,j⟩ h hx
    have u := h
    simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at u
    dsimp at hx
    by_cases a : Q.x1 < i
    · have hi : (i-1,j) ∈ Q.sites := by
        simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
        omega
      exact one_step hw hv hi h (by simp [adjacent]) (ih _ hi (by dsimp; omega))
    by_cases b : Q.x2 < j
    · have hj : (i,j-1) ∈ Q.sites := by
        simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]
        omega
      exact one_step hw hv hj h (by simp [adjacent]) (ih _ hj (by dsimp; omega))
    exact ih _ h (by dsimp; omega)

theorem few (Q : Box) : (choices Q.sites).card ≤ 4 := by
  let f := fun σ : XR Q.sites => exw Q.sites σ (Q.x1,Q.x2)
  have hf : Set.InjOn f (choices Q.sites) := by
    intro σ hσ ρ hρ h
    have u := propagate_equal (Q:=Q) (Finset.mem_filter.1 hσ).2 (Finset.mem_filter.1 hρ).2 h
    funext x
    have p := u (x.val.1-Q.x1+(x.val.2-Q.x2)).toNat x x.2 (by omega)
    simpa [exw,x.2] using p
  rw [← Finset.card_image_of_injOn hf]
  exact (Finset.card_le_univ _).trans (by exact le_refl 4)

end Probe
end FH.DT
#print axioms FH.DT.Probe.few

