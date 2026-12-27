/-
Durations in the terminal branch of FHGR.States. Free intervals have
integer length and keep both fractional endpoints. Their interiors and
both boundary planes are clear on every period copy.
-/
import FH.P84R_Run
import FH.P84R_Pick
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J k ℓ a b : ℕ} {ρ s t δ α : ℝ} {R : List FHG.Flag} {x : V3}

def heights (L : ℕ) (us : List ℕ) := us.map fun u => u*L

theorem height_sum (L us) : (heights L us).sum = us.sum * L := by
  induction us with
  | nil => simp [heights]
  | cons u us ih =>
    simp only [heights,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih]

theorem covered (h : a < b) (l : α+a*(L:ℝ) ≤ t) (r : t ≤ α+b*(L:ℝ)) :
    ∃ j, a ≤ j ∧ j < b ∧ inSlab L α j t := by
  induction b with
  | zero => omega
  | succ b ih =>
    push_cast at r
    rcases le_or_gt (α+b*(L:ℝ)) t with z|z
    · exact ⟨b,by omega,by omega,z,by linarith⟩
    have ab : a < b := by
      by_contra!
      have : a = b := by omega
      subst b
      linarith
    obtain ⟨j,k,m,w⟩ := ih ab z.le
    exact ⟨j,k,by omega,w⟩

theorem Grid.unmarked (p : Grid L J k s ρ) (h : a < b) (u : b ≤ J/L)
    (gap : FreeSpan (marked L J α R) a b)
    (l : α+a*(L:ℝ) ≤ x.2.2) (r : x.2.2 ≤ α+b*(L:ℝ)) :
    Far L J R x (70*ρ) := by
  obtain ⟨j,i,y,z⟩ := covered h l r
  exact p.outside (y.trans_le u) z (gap j i y)

structure Schedule (p : Pick P L J ℓ ρ R) (δ : ℝ) where
  es : List ℕ
  us : List ℕ
  path : Sweep (p.marks δ) 0 (J/L) es us

namespace Schedule
variable {p : Pick P L J ℓ ρ R} (v : Schedule p δ)

theorem exists_schedule (p : Pick P L J ℓ ρ R) (δ : ℝ) : Nonempty (Schedule p δ) := by
  obtain ⟨es,us,h⟩ := sweep (p.marks δ) (Nat.zero_le (J/L))
  exact ⟨⟨es,us,h⟩⟩

def free := heights L v.us
def duration := v.es.length * L

theorem marks : v.es.toFinset = p.marks δ :=
  v.path.exact_marks (fun _ h => p.grid.marked_lt h)

theorem few : v.es.length ≤ 3*R.length := by
  rw [v.path.card (fun _ h => p.grid.marked_lt h)]
  exact p.few_marks δ

theorem count (a : 1 ≤ R.length) : v.free.length ≤ 4*R.length := by
  simp only [free,heights,List.length_map]
  exact v.path.short.trans (by have := v.few;omega)

theorem positive : ∀ u ∈ v.free, 1 ≤ u := by
  intro u h
  obtain ⟨i,l,rfl⟩ := List.mem_map.mp h
  exact Nat.mul_pos (v.path.valid i l) (by have := p.grid.Lpos;omega)

theorem total : v.free.sum + v.duration = J := by
  have h := v.path.total
  rw [Nat.zero_add,add_comm] at h
  rw [free,height_sum,duration,← add_mul,h,p.grid.cyc]

theorem short : v.duration ≤ 4*R.length*L :=
  Nat.mul_le_mul_right _ (by have := v.few;omega : v.es.length ≤ 4*R.length)

theorem selected (d : 0 < δ) (e : δ < 1) : p.indices ⊆ v.es.toFinset := by
  rw [v.marks]
  exact p.kept d e

#print axioms Grid.unmarked
#print axioms exists_schedule
#print axioms count
#print axioms positive
#print axioms total
#print axioms short
#print axioms selected
end Schedule
end FH.P84R
