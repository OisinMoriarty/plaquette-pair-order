/-
  Every jump tested in a unit interpolation band is dominated by a translation-independent absolute cell count.
-/
import FH.SH_UPile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

theorem stock_mono (H : Observer) (o : Fin 3) (fl : FreeList) {f g : Jump → ℝ}
    (h : ∀ j, f j ≤ g j) : stock H o fl f ≤ stock H o fl g :=
  add_le_add (Finset.sum_le_sum fun _ _ => h _) (Finset.sum_le_sum fun _ _ => h _)

theorem stock_add (H : Observer) (o : Fin 3) (fl : FreeList) (f g : Jump → ℝ) :
    stock H o fl f + stock H o fl g = stock H o fl (fun j => f j + g j) := by
  simp only [stock,Finset.sum_add_distrib]
  ring

theorem Band.jump (h : Band p.2.2 κ) (j : Jump) :
    |mark j.site (xy p) * j.w * κ j.t| ≤
      |j.atCell (p + -Z)| + |j.atCell p| + |j.atCell (p+Z)| := by
  by_cases ht : κ j.t = 0
  · simp only [ht,mul_zero,abs_zero];positivity
  by_cases hx : j.site = xy p
  · rw [mark,if_pos hx,one_mul,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (h.small _)).trans ?_
    have hc (k : ℤ) (he : ⌊j.t⌋ = k) : j.cell = clock (xy p) k := by
      rw [Jump.cell,hx,he];rfl
    rcases h.cell ht with ht|ht|ht
    · have he : j.cell = p + -Z := by rw [hc _ ht];simp [clock,Z,xy,Prod.ext_iff,sub_eq_add_neg]
      have hw : j.atCell (p + -Z) = j.w := if_pos he
      rw [hw]
      linarith [abs_nonneg (j.atCell p),abs_nonneg (j.atCell (p+Z))]
    · have hw : j.atCell p = j.w := if_pos (hc _ ht)
      rw [hw]
      linarith [abs_nonneg (j.atCell (p + -Z)),abs_nonneg (j.atCell (p+Z))]
    · have he : j.cell = p + Z := by rw [hc _ ht];simp [clock,Z,xy,Prod.ext_iff]
      have hw : j.atCell (p + Z) = j.w := if_pos he
      rw [hw]
      linarith [abs_nonneg (j.atCell p),abs_nonneg (j.atCell (p + -Z))]
  rw [mark,if_neg hx,zero_mul,zero_mul,abs_zero]
  positivity

theorem Band.carry_le (h : Band p.2.2 κ) (H : Observer) (o : Fin 3) (fl : FreeList) :
    |carry H o fl κ (xy p)| ≤ layer H o fl p := by
  simp only [carry,layer,Pi.add_apply,slide_apply,pile,stock_add]
  exact (stock_abs _ _ _ _).trans (stock_mono _ _ _ h.jump)

#print axioms Band.carry_le
end FH.QG.SH.MF.Tr
