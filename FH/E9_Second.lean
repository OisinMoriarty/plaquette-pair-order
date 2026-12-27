/-
FH.E9_Second. Local square integrability of the Hessian and the flux gradient by Hilbert representation.
-/
import FH.E9_Dual
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}

theorem represent_coord (hu : L2s U u) (i : Fin 3) (hc : 0 ≤ C)
    (h : ∀ f, Test U f → |∫ x in U, u x * grad f x i| ≤ C * Real.sqrt (mass₂ U f)) :
    ∃ g, L2s U g ∧ ∀ f, Test U f → (∫ x in U, u x * grad f x i) = -∫ x in U, g x * f x := by
  let S : Set ((V → V) × ℝ) :=
    {s | ∃ f, Test U f ∧ s.1 = (fun x => f x • basis 0) ∧
      s.2 = -(∫ x in U, u x * grad f x i)}
  have ne : S.Nonempty := ⟨(_, _),_,zero_test U,rfl,rfl⟩
  have L : ∀ s ∈ S, L2v U s.1 := by
    rintro s ⟨f,hf,e,_⟩
    rw [e]
    exact scalarL hf.fun₂
  have add : ∀ s ∈ S, ∀ z ∈ S, ∀ c : ℝ, ((fun x => c • s.1 x + z.1 x), c*s.2 + z.2) ∈ S := by
    rintro s ⟨f,hf,e,d⟩ z ⟨g,hg,k,b⟩ c
    refine ⟨_,hf.lin hg c,?_,?_⟩
    · simp only [e,k,add_smul,mul_smul]
    · dsimp only
      rw [d,b,mul_neg,←neg_add,←integral_const_mul,
        ←integral_add ((hu.pair (hf.gr₂.comp i)).const_mul c) (hu.pair (hg.gr₂.comp i))]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [grad_lin hf.1 hg.1 c x i]
      ring
  have bound : ∀ s ∈ S, |s.2| ≤ C * Real.sqrt (en U s.1) := by
    rintro s ⟨f,hf,e,d⟩
    rw [e,d,abs_neg,basis,scalarEn]
    exact h _ hf
  obtain ⟨G,g,r,_⟩ := riesz hc ne L add bound
  refine ⟨_,g.comp 0,fun f hf => ?_⟩
  have z := r ((fun x => f x • basis 0),-(∫ x in U, u x * grad f x i)) ⟨f,hf,rfl,rfl⟩
  simp only [ip,dot_smul,basis_dot,mul_comm (f _)] at z
  rw [z,neg_neg]

theorem weak_of_control (hs : s < R) (hu : L2s (Qs R x) u) (h : TransControl (Qs s x) u) :
    ∃ G, W12 (Qs s x) u G := by
  obtain ⟨δ,d,B,_,b⟩ := h
  have z := fun i => represent_coord (hu.mono (box_sub hs.le x)) i (Real.sqrt_nonneg B)
    (fun _ hf => dq_bound_dual hf hu hs d b i)
  choose G g e using z
  exact ⟨fun y i => G i y, hu.mono (box_sub hs.le x),by_comp g,fun η hη i => e i η hη⟩

abbrev Tensor := Fin 3 → V

def Jac (U : Set V) (P : V → V) (H : V → Tensor) :=
  ∀ i, W12 U (fun y => P y i) (fun y => H y i)

theorem local_second (h : Solution (Qs R x) A u P) (ha : Law C F A t L) (hs : s < R) :
    ∃ D B, Jac (Qs s x) P D ∧ Jac (Qs s x) (fun y => A (P y)) B := by
  choose D d using fun i => weak_of_control hs (h.weak.gr.comp i) (component_control h ha hs i).1
  choose B b using fun i => weak_of_control hs ((ha.apply₂ h.weak.gr).comp i)
    (component_control h ha hs i).2
  exact ⟨fun y i => D i y,fun y i => B i y,d,b⟩

#print axioms local_second
end FHE.Interior
