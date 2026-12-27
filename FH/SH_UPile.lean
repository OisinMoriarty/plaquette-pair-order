/-
  A three-layer absolute jump bound to dominate all registration errors at a common integer translation.
-/
import FH.SH_UPulse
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

theorem Variation.add (hf : Variation μ f A) (hg : Variation μ g B) :
    Variation μ (f+g) (A+B) := by
  intro S
  refine ((hf S).add (hg S)).shrink fun fl _ => ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

theorem Variation.turn (hf : Variation μ f A) (o : Fin 3) :
    Variation μ (Tr.turn o f) A := by
  intro S
  simpa only [Tr.turn,Finset.sum_image (rot_inj o).injOn] using hf (S.image (rot o))

def pile (H : Observer) (o : Fin 3) : Sheet :=
  fun fl p => stock H o fl (fun j => |j.atCell p|)

def layer (H : Observer) (o : Fin 3) : Sheet :=
  slide (-Z) (pile H o) + pile H o + slide Z (pile H o)

theorem pile_nn (H : Observer) (o : Fin 3) (fl : FreeList) (p : Pos) :
    0 ≤ pile H o fl p := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem pile_tv (h : Honest μ H) (hm : Paid μ (massBound H) M) (o : Fin 3) :
    Variation μ (pile H o) M := by
  intro S
  refine hm.shrink fun fl hh => ?_
  simp only [abs_of_nonneg (pile_nn H o fl _)]
  simp only [pile,stock_sum]
  refine stock_le h.graph (h.moves fl hh) _ _ fun j => ?_
  simp only [Jump.atCell,abs_ite,abs_zero,Finset.sum_ite_eq]
  split <;> [exact le_rfl;exact abs_nonneg _]

theorem layer_tv (h : Honest μ H) (hm : Paid μ (massBound H) M) (o : Fin 3) :
    Variation μ (layer H o) (3*M) := by
  have he := pile_tv h hm o
  rw [show 3*M=M+M+M by ring]
  exact ((he.tr _).add he).add (he.tr _)

theorem layer_nn (H : Observer) (o : Fin 3) (fl : FreeList) (p : Pos) :
    0 ≤ layer H o fl p :=
  add_nonneg (add_nonneg (pile_nn _ _ _ _) (pile_nn _ _ _ _)) (pile_nn _ _ _ _)

#print axioms layer_tv
end FH.QG.SH.MF.Tr
