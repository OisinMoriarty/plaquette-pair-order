/-
FH.E9_Tangent. A.e. supporting potential for the derivative pair from a countable dense family of translations.
-/
import FH.E9_Blow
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

structure Tangent (D B : Tensor) (g : V → ℝ) (K : ℝ) : Prop where
  range : ∀ z, g z ∈ Set.Icc 0 (K * sq z)
  plane : ∀ v, Sub g (mv D v) (mv B v)

theorem at_direction (h : Law C F A t L) (a : aligns P Y m v x)
    (b : aligns (fun y => A (P y)) Z' m v x) (w z : V) :
    dot (mv (Z' x) v) (w-z) ≤
      blowLimit F A (P x) m w - blowLimit F A (P x) m z +
      (L+1)*sq (z - mv (Y x) v) := by
  let l := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
  have h₀ : l ≤ atTop := Ultrafilter.of_le _
  unfold aligns at a b
  have u := ((dot_c (a:=fun x : V => x) (b:=fun _ => w-z) continuous_id continuous_const).tendsto (mv (Z' x) v)).comp (b.mono_left h₀)
  have r := (sq_cont.tendsto (z - mv (Y x) v)).comp ((a.mono_left h₀).const_sub z)
  have c := ((blow_tend h (P x) m w).sub (blow_tend h (P x) m z)).add
    (r.const_mul (L+1))
  exact le_of_tendsto_of_tendsto u c (Eventually.of_forall fun n =>
    blow_plane h (P x) (P (x + tick (m n) • v)) w z (tick_pos _))

theorem at_point (h : Law C F A t L) (hd : DenseRange d)
    (a : ∀ k, aligns P Y m (d k) x ∧ aligns (fun y => A (P y)) Z' m (d k) x) :
    Tangent (Y x) (Z' x) (blowLimit F A (P x) m) (L+1) := by
  let g := blowLimit F A (P x) m
  have b (v w z : V) : dot (mv (Z' x) v) (w-z) ≤
      g w - g z + (L+1)*sq (z - mv (Y x) v) := by
    refine hd.induction_on (p:=fun y => dot (mv (Z' x) y) (w-z) ≤
      g w - g z + (L+1)*sq (z - mv (Y x) y)) v ?_
      (fun k => at_direction h (a k).1 (a k).2 w z)
    exact isClosed_le (dot_c (mv_cont _) continuous_const)
      (continuous_const.add (continuous_const.mul (sq_cont.comp
        (continuous_const.sub (mv_cont _)))))
  refine ⟨blow_limit_range h (P x) m,fun v w => ?_⟩
  have u := b v w (mv (Y x) v)
  rw [sub_self,sq_zero',mul_zero,add_zero] at u
  exact (add_le_add le_rfl u).trans_eq (add_sub_cancel _ _)

theorem ae_tangent (h : Law C F A t L)
    (a : Jac (Qs R x) P Y) (b : Jac (Qs R x) (fun y => A (P y)) Z') (hs : s < R) :
    ∀ᵐ y ∂volume.restrict (Qs s x), ∃ g, Tangent (Y y) (Z' y) g (L+1) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq V
  obtain ⟨m,_,e⟩ := joint_deriv a b hs d
  exact e.mono fun y hy => ⟨_,at_point h hd hy⟩

#print axioms ae_tangent
end FHE.Interior
