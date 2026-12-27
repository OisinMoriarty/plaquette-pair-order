/-
Mark the containing slab and its two neighbours on the time circle.
Using all three removes boundary choices, including at exact seams.
An unmarked interval avoids the full 70ρ neighbourhood on every lift.
-/
import FH.P84R_Deep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {L J k n j : ℕ} {s ρ t u α : ℝ}
    {R : List FHG.Flag} {x : V3} {A : Shift} {z m : ℤ}

def circ (n : ℕ) (z : ℤ) := (z % n).toNat

theorem circ_lt (h : 0 < n) (z : ℤ) : circ n z < n := by
  have p : 0 < (n:ℤ) := by exact_mod_cast h
  exact (Int.toNat_lt (Int.emod_nonneg _ p.ne')).mpr (Int.emod_lt_of_pos _ p)

theorem circ_eq (h : j < n) (a : (j:ℤ) = z + m*n) : circ n z = j := by
  unfold circ
  rw [← Int.add_mul_emod_self_right z m n,← a,Int.emod_eq_of_lt
    (Int.natCast_nonneg _) (by exact_mod_cast h),Int.toNat_natCast]

def near3 (n : ℕ) (z : ℤ) := ({circ n (z-1),circ n z,circ n (z+1)} : Finset ℕ)

theorem near3_card (n z) : (near3 n z).card ≤ 3 := by
  unfold near3
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem near3_lt (h : 0 < n) (z : ℤ) (a : j ∈ near3 n z) : j < n := by
  simp only [near3,Finset.mem_insert,Finset.mem_singleton] at a
  rcases a with rfl|rfl|rfl <;> exact circ_lt h _

theorem near3_mem (h : j < n) (i : z+m*n-1 ≤ (j:ℤ)) (l : (j:ℤ) ≤ z+m*n+1) :
    j ∈ near3 n z := by
  simp only [near3,Finset.mem_insert,Finset.mem_singleton]
  rcases lt_trichotomy (j:ℤ) (z+m*n) with p|p|p
  · exact Or.inl (circ_eq (m:=m) h (by omega)).symm
  · exact Or.inr (Or.inl (circ_eq h p).symm)
  exact Or.inr (Or.inr (circ_eq (m:=m) h (by omega)).symm)

def parentTime (L : ℕ) (α t : ℝ) := ⌊(t-α)/L⌋
def inSlab (L : ℕ) (α : ℝ) (j : ℕ) (t : ℝ) : Prop :=
  α+j*(L:ℝ) ≤ t ∧ t ≤ α+j*(L:ℝ)+L

def marked (L J : ℕ) (α : ℝ) (R : List FHG.Flag) :=
  Finset.univ.biUnion fun i : Fin R.length => near3 (J/L) (parentTime L α (R.get i).x.2.2)

theorem marked_card (L J α R) : (marked L J α R).card ≤ 3*R.length := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin R.length, 3 := Finset.sum_le_sum fun _ _ => near3_card _ _
    _ = _ := by simp [mul_comm]

theorem overlap {x y : ℝ} (a : 0 < (L:ℝ))
    (i : α+z*L ≤ x) (i' : x ≤ α+z*L+L)
    (h : inSlab L α j y) (g : |x-y| < L) :
    z-1 ≤ (j:ℤ) ∧ (j:ℤ) ≤ z+1 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp g
  constructor
  · by_contra! n
    have u : (j:ℝ)+2 ≤ z := by exact_mod_cast (by omega : (j:ℤ)+2 ≤ z)
    linarith [mul_le_mul_of_nonneg_right u a.le,h.2]
  by_contra! n
  have u : (z:ℝ)+2 ≤ j := by exact_mod_cast (by omega : z+2 ≤ (j:ℤ))
  linarith [mul_le_mul_of_nonneg_right u a.le,h.1]

namespace Grid
variable (p : Grid L J k s ρ)
include p

theorem marked_lt (a : j ∈ marked L J α R) : j < J/L := by
  obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp a
  exact near3_lt p.times _ h

theorem period (m : ℤ) :
    ((m*(J/L:ℕ):ℤ):ℝ) * L = (m:ℝ)*J := by
  rw [Int.cast_mul,Int.cast_natCast]
  rw [mul_assoc,← Nat.cast_mul,p.cyc]

theorem containing (t α : ℝ) (m : ℤ) :
    let z := parentTime L α t + m*(J/L:ℕ)
    α + z*(L:ℝ) ≤ t + m*J ∧ t + m*J ≤ α + z*(L:ℝ)+L := by
  dsimp only
  rw [Int.cast_add,add_mul,p.period]
  have i := (le_div_iff₀ p.size).mp (Int.floor_le ((t-α)/L))
  have l := (div_lt_iff₀ p.size).mp (Int.lt_floor_add_one ((t-α)/L))
  unfold parentTime
  constructor <;> linarith

theorem mark_of (a : j < J/L) (h : inSlab L α j t)
    (i : Fin R.length) (m : ℤ) (d : |t-((R.get i).x.2.2+m*J)| ≤ 70*ρ) :
    j ∈ marked L J α R := by
  obtain ⟨v,w⟩ := p.containing (R.get i).x.2.2 α m
  have b : 70*ρ < L := by linarith [p.high,p.wide,p.long]
  have l := overlap p.size v w h (by rw [abs_sub_comm];exact d.trans_lt b)
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,near3_mem a l.1 l.2⟩

theorem away (a : j < J/L) (h : inSlab L α j t) (u : j ∉ marked L J α R)
    (e : FHG.Flag) (i : e ∈ R) (m : ℤ) : 70*ρ < |t-(e.x.2.2+m*J)| := by
  obtain ⟨r,rfl⟩ := List.mem_iff_get.mp i
  exact lt_of_not_ge fun y => u (p.mark_of a h r m y)

theorem outside (a : j < J/L) (h : inSlab L α j x.2.2) (u : j ∉ marked L J α R) :
    Far L J R x (70*ρ) := by
  rintro e d ⟨k,w⟩
  exact (p.away a h u e d k.2.2).not_ge w.2.2

end Grid

#print axioms marked_card
#print axioms Grid.mark_of
#print axioms Grid.away
#print axioms Grid.outside
end FH.P84R
