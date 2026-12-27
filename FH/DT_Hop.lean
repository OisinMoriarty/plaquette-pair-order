/-
Turn a horizontal current probe into a sum over individual hops. The additive division identity is the sum version of HX_WV.split_prod.
-/
import FH.DT_Contract
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

section
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
theorem split_sum (D : Dv I B Q S) (f : Ev → ℝ) (ℓ : List Ev) :
    (ℓ.map f).sum = ((ℓ.filter fun y => Cr I B y.1 y.2).map f).sum + ∑ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2).map f).sum := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : Cr I B y.1 y.2
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by rw [List.filter_cons_of_neg (by simpa using h i hi)]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      have h' := h
      unfold Cr at h'; push_neg at h'
      obtain ⟨i, hi, hin⟩ := h'
      rw [← Finset.add_sum_erase I _ hi, ← Finset.add_sum_erase I _ hi, List.filter_cons_of_pos (by simpa using hin), List.map_cons, List.sum_cons]
      have : ∑ x ∈ I.erase i, (((y :: ℓ).filter fun y => inP (B x) y.1 y.2).map f).sum = ∑ x ∈ I.erase i, ((ℓ.filter fun y => inP (B x) y.1 y.2).map f).sum :=
        Finset.sum_congr rfl fun j hj => by
          rw [List.filter_cons_of_neg]
          simp only [decide_eq_true_eq]
          exact fun h2 => Finset.ne_of_mem_erase hj (D.inj (Finset.mem_of_mem_erase hj) hi h2 hin)
      rw [this]; ring

theorem list_bound (F : Ev → ℝ) (u : ∀ y, F y ≤ 500) (ℓ : List Ev) :
    (ℓ.map F).sum ≤ 500 * ℓ.length := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [u y]

theorem hop_split (D : Dv I B Q S) {F : Ev → ℝ} (u : ∀ y, F y ≤ 500) (ℓ : List Ev) :
    (ℓ.map F).sum ≤ 500 * (ℓ.filter fun y => Cr I B y.1 y.2).length +
      ∑ i ∈ I, ((innerList (B i) ℓ).map F).sum := by
  rw [split_sum D]
  exact add_le_add (list_bound F u _) le_rfl
end

def hop (q : Prism i) (c : Colors i) (t : ℝ) (α : boxRoots m L i c → ℝ) (y : Ev) :=
  coeff q c α (arrival m L t q.1.2.1 y) * (Jm q.1.2.1 y.2:ℝ)

theorem hop_bound (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hα : ∀ z, |α z| ≤ 1) (q : Prism i) (y : Ev) :
    hop q c t α y ≤ 500 := by
  refine le_trans (le_abs_self _) ?_
  rw [hop,abs_mul]
  exact (mul_le_mul (coeff_bound a.size b.size hα q _) (jump _ _) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem atom_charge (q : Prism i) (c : Colors i) (t : ℝ) (α : boxRoots m L i c → ℝ) (y : Ev) :
    ∑ g : Grid m L, coeff q c α g * (Net.atom m L t q.1.2.1 g y:ℝ) = hop q c t α y := by
  rw [Finset.sum_eq_single_of_mem (arrival m L t q.1.2.1 y) (Finset.mem_univ _)]
  · simp [Net.atom,hop]
  · intro g _ ne
    simp [Net.atom,Ne.symm ne]

theorem stream_charge (q : Prism i) (c : Colors i) (t : ℝ) (α : boxRoots m L i c → ℝ)
    (ℓ : List Ev) :
    ∑ g : Grid m L, coeff q c α g * (((ℓ.map (Net.atom m L t q.1.2.1 g)).sum:ℤ):ℝ) =
      (ℓ.map (hop q c t α)).sum := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add,Finset.sum_add_distrib]
    rw [atom_charge,ih]

theorem lawX_hop (P : Params) (t : ℝ) {q : Prism i} (c : Colors i)
    (α : boxRoots m L i c → ℝ) (h : THist) (ho : q.1.1.1 = true) :
    lawX P t q c α h = (h.2.map (hop q c t α)).sum := by
  rw [lawX_sum,ho]
  exact stream_charge _ _ _ _ _

end Oct
end FH.DT
#print axioms FH.DT.Oct.lawX_hop
#print axioms FH.DT.Oct.hop_split

