/-
Weighted disagreements supported on a finite set of cells cost at most one part in 1024 per cell.
-/
import FH.CY_QHit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

open FH.RiskH.Prim
variable {Γ : FHG.Graph}
attribute [local irreducible] FHG.cps

def Light (d J : ℕ) (f : Finset Cell → ℝ) : Prop :=
  ∀ z (D : Finset (Finset Cell)), (∀ X ∈ D, z ∈ X) → (∀ X ∈ D, OpenCell d J X) →
    ∑ X ∈ D, |f X| ≤ 1/2048

def Coins (d J : ℕ) (f : Finset Cell → ℝ) : ℝ :=
  ∑' X, kap d J (tcells d J) X * f X

omit [NeZero d] [NeZero J]
theorem cell_charge {f g : Finset Cell → ℝ} {E : Finset Cell} (hf : Light d J f)
    (hg : Light d J g) (heq : ∀ X, OpenCell d J X → Disjoint E X → f X = g X) :
    |Coins d J f - Coins d J g| ≤ E.card / (1024:ℝ) := by
  refine diff_sum (by positivity) fun T => ?_
  let D := T.filter (OpenCell d J)
  calc
    _ = ∑ X ∈ D, |kap d J (tcells d J) X * f X - kap d J (tcells d J) X * g X| := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro X hX he
      have hz : kap d J (tcells d J) X = 0 := by
        by_contra ne
        exact he (Finset.mem_filter.mpr ⟨hX,ne⟩)
      simp [hz]
    _ ≤ ∑ X ∈ D, ∑ z ∈ E, if z ∈ X then |f X| + |g X| else 0 := by
      refine Finset.sum_le_sum fun X hX => ?_
      have hp : 0 ≤ ∑ z ∈ E, if z ∈ X then |f X| + |g X| else 0 :=
        Finset.sum_nonneg fun _ _ => by split <;> positivity
      by_cases hd : Disjoint E X
      · conv_lhs => rw [heq X (Finset.mem_filter.mp hX).2 hd,sub_self,abs_zero]
        exact hp
      obtain ⟨z,hz,hx⟩ := Finset.not_disjoint_iff.mp hd
      have hu := Finset.single_le_sum (s:=E)
        (f:=fun z => if z ∈ X then |f X| + |g X| else 0)
        (fun z _ => by dsimp only;split <;> positivity) hz
      dsimp only at hu
      rw [if_pos hx] at hu
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (FH.R4.kap_le ..)).trans
        ((abs_sub _ _).trans hu)
    _ ≤ ∑ _z ∈ E, (1/1024:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_filter,Finset.sum_add_distrib]
      let W := D.filter fun X => z ∈ X
      have hz : ∀ X ∈ W, z ∈ X := fun _ hX => (Finset.mem_filter.mp hX).2
      have ht : ∀ X ∈ W, OpenCell d J X :=
        fun _ hX => (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
      exact (add_le_add (hf z W hz ht) (hg z W hz ht)).trans (by norm_num)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem graph_charge {f g : Finset Cell → ℝ} (hf : Light d J f)
    (hg : Light d J g) (h : FHGR.U.NoIso Γ)
    (heq : ∀ X, OpenCell d J X → Disjoint (hit (FHG.liftM d J Γ.marks)) X → f X = g X) :
    |Coins d J f - Coins d J g| ≤ Γ.E / (4:ℝ) := by
  have hc : ((hit (FHG.liftM d J Γ.marks)).card:ℝ) ≤ 250*Γ.E := by exact_mod_cast hit_lift h d J
  exact (cell_charge hf hg heq).trans (by linarith)

#print axioms graph_charge
end FH.CY.GT
