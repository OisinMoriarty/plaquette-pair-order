/-
  Uniform volume estimates for hard physical cell readings on the original lattice.
-/
import FH.SH_QUnits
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

theorem int_sum (i : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Ico i (i+n), f j = ∑ j ∈ Finset.range n, f (i+j) := by
  symm
  refine Finset.sum_bij (fun j _ => i+j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico];dsimp only;omega
  · intro j _ k _ e;dsimp only at e;omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨(j-i).toNat, Finset.mem_range.mpr (by omega), by dsimp only;omega⟩

theorem at3_eq (i j k : ℕ) : at3 i j k = ((i:ℤ),(j:ℤ),(k:ℤ)) := by
  simp [at3,X,Y,Z]

theorem grid_eval (d a b : ℕ) (f : Sheet) (fl : FreeList) (p : Pos) :
    roll X d (plate a b f) fl p = ∑ z ∈ grid p d a b, f fl z := by
  have hh (i j k : ℕ) : p + i • X + j • Y + k • Z =
      (p.1+i,p.2.1+j,p.2.2+k) := by
    rw [add_assoc,add_assoc,←add_assoc (i•X),←at3,at3_eq]
    rfl
  simp only [plate,roll_apply,hh,grid,Finset.sum_product,int_sum]

theorem Energy.zero (hc : 0 ≤ C) :
    Energy μ S 0 V C := by
  intro x
  have ht := (Paid.const μ (le_refl 0)).cost hc
  simpa [gain,hfun] using ht

theorem Quotes.hard (h : Quotes μ H S r α ε C A B σ) (o : Fin 3) :
    Small μ S (hard H o) r (factor C ε*A) (factor C ε*B) σ := by
  intro n hn hr d a b hd ha hu
  by_cases hb : 0 < b
  · simpa only [Energy,grid_eval,hard_total H o _ _ _ _ hb] using h.current o hn hr hb hd ha hu
  · have hf := factor_pos h.price h.tilts.pos
    have h₁ := zero_le_one.trans h.base
    have h₂ := (Nat.cast_nonneg _).trans h.size
    rw [show b = 0 by omega]
    simp only [plate,roll_zero,map_zero]
    exact Energy.zero (by unfold Patch.rate;positivity)

#print axioms Quotes.hard
end FH.QG.SH.MF.Tr
