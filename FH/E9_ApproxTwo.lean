/-
FH.E9_ApproxTwo. Local mollification with two derivatives and strong fourth-power convergence.
-/
import FH.E9_VectorFour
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
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

def hh (D : Tensor) := ∑ i, sq (D i)
theorem hh_nn (D : Tensor) : 0 ≤ hh D := Finset.sum_nonneg fun _ _ => sq_nn _

theorem Jac.ihh (h : Jac U P Y) : IntegrableOn (fun y => hh (Y y)) U :=
  integrable_finset_sum _ (fun i _ => (h i).gr.isq)

theorem hess_cont (h : Smooth f) : Continuous (hess f) :=
  continuous_pi (fun i => grad_cont' (grad_sm h i))

theorem VTwo.mono (h : VTwo U S P) (e : W ⊆ U) : VTwo W S P :=
  fun i => (h i).mono e

theorem moll_htwo (hs : s < R) (hu : W12 (Qs R x) u P) (hp : Jac (Qs R x) P Y) (i : Fin 3) :
    VTwo (Qs s x) (fun n y => hess (moll (R-s) (Qs R x) u n) y i) (fun y => Y y i) := by
  have hd := sub_pos.mpr hs
  have mu := meas_Qs R x
  intro j
  refine (moll_dtwo hd mu (hp i) (box_sub hs.le x) (thicker hs x) j).congr
    (meas_Qs s x) (fun n => (smooth_pair (grad_sm (moll_sm hd mu hu.fn n) i) s x).gr.comp j) ?_
  intro n y hy
  have e : (fun z => grad (moll (R-s) (Qs R x) u n) z i) =ᶠ[𝓝 y]
      moll (R-s) (Qs R x) (fun z => P z i) n := by
    filter_upwards [(open_box _ _).mem_nhds hy] with z hz using
      moll_grad hd mu hu (thicker hs x z hz) n i
  exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) (Pi.single j 1)

structure Approx₂ (U : Set V) (φ : ℕ → V → ℝ) (u : V → ℝ)
    (P : V → V) (Y : V → Tensor) : Prop where
  sm : ∀ n, Smooth (φ n)
  val : Two U φ u
  grad₂ : VTwo U (fun n => grad (φ n)) P
  grad₄ : VFourLim U (fun n => grad (φ n)) P
  high : ∀ i, VTwo U (fun n y => hess (φ n) y i) (fun y => Y y i)

theorem approx₂ (hs : s < R) (hu : W12 (Qs R x) u P) (hp : Jac (Qs R x) P Y) :
    ∃ φ, Approx₂ (Qs s x) φ u P Y := by
  obtain ⟨r,a,b⟩ := exists_between hs
  let φ := moll (R-r) (Qs R x) u
  have m : ∀ n, Smooth (φ n) := moll_sm (sub_pos.mpr b) (meas_Qs R x) hu.fn
  have v : VTwo (Qs r x) (fun n => grad (φ n)) P := moll_dtwo
    (sub_pos.mpr b) (meas_Qs R x) hu (box_sub b.le x) (thicker b x)
  refine ⟨φ,m,moll_two (sub_pos.mpr b) (meas_Qs R x) hu.fn (box_sub hs.le x),
    v.mono (box_sub a.le x),?_,fun i => (moll_htwo b hu hp i).mono (box_sub a.le x)⟩
  intro i
  exact strong_four a ((hp i).mono (meas_Qs R x) (box_sub b.le x))
    (fun n => smooth_pair (grad_sm (m n) i) _ _) (v i) (moll_htwo b hu hp i)

#print axioms approx₂
end FHE.Interior
