/-
FH.E9_Balance. Two weak product tests prove the identity for the trace density against compactly supported smooth weights.
-/
import FH.E9_Sign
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

structure Balance (U : Set V) (f : V → ℝ) : Prop where
  int : IntegrableOn f U
  zero : (∫ y in U, f y) = 0

namespace Balance

theorem of_eq (h : Balance U f) (a : ∀ x, f x = g x) : Balance U g :=
  (funext a : f = g) ▸ h

theorem plus (h : Balance U f) (a : Balance U g) : Balance U (fun x => f x + g x) :=
  ⟨h.int.add a.int,by rw [integral_add h.int a.int,h.zero,a.zero,add_zero]⟩

theorem minus (h : Balance U f) (a : Balance U g) : Balance U (fun x => f x - g x) :=
  ⟨h.int.sub a.int,by rw [integral_sub h.int a.int,h.zero,a.zero,sub_zero]⟩

theorem times (h : Balance U f) (c : ℝ) : Balance U (fun x => c*f x) :=
  ⟨h.int.const_mul _,by rw [integral_const_mul,h.zero,mul_zero]⟩

theorem sum {ι : Type} {G : ι → V → ℝ} (h : ∀ i, Balance U (G i)) (s : Finset ι) :
    Balance U (fun x => ∑ i ∈ s, G i x) :=
  ⟨integrable_finset_sum _ fun i _ => (h i).int,
    by rw [integral_finset_sum _ (fun i _ => (h i).int)];simp only [(h _).zero,Finset.sum_const_zero]⟩

theorem cut (hs : s < R) (hf : Test (Qs s x) f) (hu : W12 (Qs R x) u P)
    (hj : L2v (Qs R x) J) (hd : DivFree (Qs R x) J) :
    Balance (Qs s x) (fun y => dot (J y) (cutgrad f u P y)) := by
  have sub := box_sub hs.le x
  have g := hu.mono (meas_Qs R x) sub
  exact ⟨(hj.mono sub).dot (prod_cut hf g.fn g.gr),
    test_pair hs hf hu (hj.mono sub) (hd.mono (meas_Qs R x) sub)⟩

theorem to_le (h : Balance U f) (a : IntegrableOn u U)
    (b : IntegrableOn g U) (e : ∀ᵐ y ∂volume.restrict U, u y ≤ g y + f y) :
    (∫ y in U, u y) ≤ ∫ y in U, g y := by
  have z := integral_mono_ae a (b.add h.int) e
  rw [integral_add' b h.int,h.zero,add_zero] at z
  exact z

end Balance

def hess (f : V → ℝ) (y : V) : Tensor := second f y

def form (D : Tensor) (v : V) := dot v (mv D v)

def curvature (f : V → ℝ) (y z : V) := form (hess f y) z

theorem double_product (f : V → ℝ) (J : V → V) (Y : V → Tensor) (y : V) :
    (∑ i, dot (column Y i y) (cutgrad f (fun z => J z i) (fun z => Y z i) y)) -
      (∑ j, dot (J y) (cutgrad (fun z => grad f z j) (fun z => J z j) (fun z => Y z j) y)) =
    f y * mu (Y y) - curvature f y (J y) := by
  simp only [column,cutgrad,dot,mu,curvature,form,hess,mv,second,
    Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem jac_balance (hs : s < R) (hf : Test (Qs s x) f)
    (p : Jac (Qs R x) J Y) (d : DivFree (Qs R x) J) :
    Balance (Qs s x) (fun y => f y * mu (Y y) - curvature f y (J y)) := by
  have a := Balance.sum (fun i => Balance.cut hs hf (p i) (p.col i) (p.free_col d i))
    Finset.univ
  have b := Balance.sum (fun i => Balance.cut hs (hf.der i) (p i) p.field d) Finset.univ
  exact (a.minus b).of_eq (double_product f J Y)

#print axioms jac_balance
end FHE.Interior
