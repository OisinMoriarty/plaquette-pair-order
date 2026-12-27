/-
FH.E9_Level. Uniform bounds on the union of the doubled stopping cubes.
-/
import FH.E9_OneLevel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

structure Level (U : Set V) (P : V → V) (C K : ℝ) : Prop where
  meas : MeasurableSet U
  fin : volume U < ⊤
  first : L2v U P
  second : L4v U P
  charge : en₄ U P ≤ 512*C*K * en U P
  vol : K^2 * volume.real U ≤ 4096 * en₄ U P

theorem level (b : Bounds R x C P) (c : ∀ i, dist (o i) x ≤ R/8)
    (k : 0 ≤ K) (h : ∀ i, SelectedRadius R P K (o i) (r₁ i)) :
    Level (cubes o (fun i => 2*r₁ i) Finset.univ) P C K ∧
    cubes o (fun i => 2*r₁ i) Finset.univ ⊆ Qs (R/2) x := by
  let U := cubes o (fun i => 2*r₁ i) Finset.univ
  have l : U ⊆ Qs (R/2) x := cube_sub fun i _ => (h i).inner (c i)
  have r := box_sub (half_le_self b.pos.le) x
  have w := l.trans r
  have p := b.first.mono w
  have q := b.second.mono w
  obtain ⟨D,t,u,v⟩ := greedy o (r₁:=fun i => 2*r₁ i)
    (fun i => mul_pos two_pos (h i).pos) Finset.univ
  have a : U ⊆ cubes o (fun i => 8*r₁ i) D := by
    simpa only [U,←mul_assoc,show (4:ℝ)*2=8 by norm_num] using v
  have sub : cubes o (fun i => 2*r₁ i) D ⊆ U := cubes_mono (fun _ => le_rfl) t o
  refine ⟨⟨cube_meas _ _ _,(measure_mono w).trans_lt (box_fin _ _),p,q,?_,?_⟩,l⟩
  · have hc := b.cost
    have g := cover_le (f:=fourth P)
      (fun i _ => (b.second.mono (((h i).inside (c i)).trans r)).int) (fourth_pos _) a
    have e := disjoint_le p.isq (fun _ => sq_nn _) u sub
    refine g.trans (le_trans ?_ (mul_le_mul_of_nonneg_left e
      (by positivity : 0 ≤ 512*C*K)))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).first b (c i) k
  · have e := disjoint_le q.int (fourth_pos _) u sub
    refine (mul_le_mul_of_nonneg_left (volume_cover a) (sq_nonneg _)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4096)))
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).second b (c i)

#print axioms level
end FHE.Interior
