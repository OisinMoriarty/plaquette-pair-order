/-
FH.E9_Cut. Cutoff times a weak function is a valid divergence test. The gradient and the compact support estimate pass to the limit.
-/
import FH.E9_Weight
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

def cutgrad (f u : V → ℝ) (P : V → V) (x : V) := f x • P x + u x • grad f x

theorem prod_cut (hf : Test U f) (hu : L2s U u) (hp : L2v U P) :
    L2v U (cutgrad f u P) :=
  (hp.coeff hf.bounded).add (by_comp fun i => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm (u _)]
    exact hu.coeff (hf.dbounded i))

theorem cut_limit (hs : s < R) (hf : Test (Qs s x) f) (hu : W12 (Qs R x) u P) :
    ∃ φ : ℕ → V → ℝ, (∀ n, Test (Qs s x) (φ n)) ∧
      Two (Qs s x) φ (fun y => f y*u y) ∧
      VTwo (Qs s x) (fun n => grad (φ n)) (cutgrad f u P) := by
  have hd := sub_pos.mpr hs
  have mu := meas_Qs R x
  let v := moll (R-s) (Qs R x) u
  have sm : ∀ n, Smooth (v n) := moll_sm hd mu hu.fn
  have sub := box_sub hs.le x
  have a : Two (Qs s x) v u := moll_two hd mu hu.fn sub
  have b : VTwo (Qs s x) (fun n => grad (v n)) P :=
    moll_dtwo hd mu hu sub (thicker hs x)
  refine ⟨fun n y => f y * v n y, fun n => hf.prod (sm n),a.coeff hf.bounded,?_⟩
  intro i
  simp only [grad_prod hf.1 (sm _),cutgrad,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    mul_comm _ (grad f _ i)]
  exact ((b i).coeff hf.bounded).add (a.coeff (hf.dbounded i))

theorem test_pair (hs : s < R) (hf : Test (Qs s x) f) (hu : W12 (Qs R x) u P)
    (hj : L2v (Qs s x) J) (hd : DivFree (Qs s x) J) :
    ip (Qs s x) J (cutgrad f u P) = 0 := by
  obtain ⟨φ,hφ,_,p⟩ := cut_limit hs hf hu
  have z := (VTwo.const hj).inner p
  exact tendsto_nhds_unique z
    (tendsto_const_nhds.congr (fun n => (hd _ (hφ n)).symm))

theorem poincare_cut (hs : s < R) (h₀ : 0 < s) (hf : Test (Qs s x) f)
    (hu : W12 (Qs R x) u P) :
    Real.sqrt (mass₂ (Qs s x) (fun y => f y * u y)) ≤
    2 * (|x 0| + s) * Real.sqrt (en (Qs s x) (cutgrad f u P)) := by
  obtain ⟨φ,hφ,a,p⟩ := cut_limit hs hf hu
  exact le_of_tendsto_of_tendsto a.mass.sqrt (p.energy.sqrt.const_mul _)
    (Eventually.of_forall fun n => zero_poincare (meas_Qs s x) (hφ n) (box_bound x)
      (add_nonneg (abs_nonneg _) h₀.le))

theorem cut_test (hs : s < R) (hf : Test (Qs s x) f) (hu : W12 (Qs R x) u P) :
    W12 (Qs s x) (fun y => f y * u y) (cutgrad f u P) := by
  obtain ⟨φ,hφ,a,p⟩ := cut_limit hs hf hu
  refine ⟨a.lim,p.lim,fun η hη i => ?_⟩
  have z := a.inner (hη.gr₂.comp i)
  have w := ((p i).inner hη.fun₂).neg
  exact tendsto_nhds_unique z (w.congr (fun n => ((hφ n).weak₂.weak η hη i).symm))

#print axioms test_pair
#print axioms cut_test
end FHE.Interior
