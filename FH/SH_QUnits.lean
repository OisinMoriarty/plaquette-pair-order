/-
  The physical reading of any integer rectangle is exactly the sum of its individual unit-cell readings.
-/
import FH.SH_QQuotes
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

def atom (p : Pos) := brick p 1 1 1 one_pos

theorem atom_iff {v : V3} {p : Pos} : v ∈ region (atom p) ↔ slot v = p := by
  rw [atom,brick_mem,grid_mem]
  simp only [Prod.ext_iff]
  omega

theorem atoms_disjoint (I : Finset Pos) :
    (I:Set Pos).PairwiseDisjoint fun p => region (atom p) :=
  fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ =>
    hne ((atom_iff.mp h₁).symm.trans (atom_iff.mp h₂))

def atoms (I : Finset Pos) (o : Fin 3) : Boxes Pos where
  I := I
  R := atom
  z := fun _ => axis o
  b := 0
  sep := atoms_disjoint _
  small := by simp [n3]
  unit := fun _ _ => by simp [unit_axis]

theorem atoms_eq (p : Pos) (d a b : ℕ) (hb : 0 < b) (o : Fin 3) :
    (atoms (grid p d a b) o).val = step (brick p d a b hb) (axis o) := by
  classical
  funext x t
  let L := atoms (grid p d a b) o
  by_cases h : slot (point x t) ∈ grid p d a b
  · rw [step,if_pos (brick_mem.mpr h),L.val_in x t (i:=slot (point x t)) h
      (atom_iff.mpr rfl)]
    exact zero_add _
  · rw [step,if_neg (mt brick_mem.mp h),L.val_out]
    · rfl
    · intro i hi hh
      exact h ((atom_iff.mp hh).symm ▸ (show i ∈ grid p d a b from hi))

theorem current_null (t : Boxes ι) (ht : t.b = 0) (h : MHist) (P : Params) :
    current P h t.val = t.reads P h := by
  classical
  have h₁ := t.edges h.Q h.G
  have h₂ := t.jumps (FH.HX.Cu.lst h.fl.2.1 h.fl.2.2)
  have h₃ := t.vert_diff P h.Q h.lam.wlo (logbook h)
  have hn : edgeX h.Q 1 h.G (fun _ => t.b) = 0 := by
    change aggregate _ _ (displacement h.G t.b) = 0
    simp [aggregate,ht,displacement]
  have hm (e : FreeEvent) : BR.mvE t.b e = 0 := by
    rw [ht];cases e <;> simp [BR.mvE]
  rw [hn,sub_zero] at h₁
  simp only [hm,sub_zero] at h₂
  simp only [ht,Pi.zero_apply,zero_mul,sub_zero] at h₃
  rw [current,h₁,h₂,h₃]
  simp only [Boxes.reads,reading,current,Boxes.part,Finset.sum_add_distrib]

def hard (H : Observer) (o : Fin 3) : Sheet := fun fl p => H.J o (atom p) fl

theorem hard_total (H : Observer) (o : Fin 3) (p : Pos) (d a b : ℕ) (hb : 0 < b)
    (fl : FreeList) :
    ∑ z ∈ grid p d a b, hard H o fl z = H.J o (brick p d a b hb) fl := by
  unfold Observer.J reading
  rw [←atoms_eq,current_null _ rfl]
  rfl

#print axioms hard_total
end FH.QG.SH.MF.Tr
