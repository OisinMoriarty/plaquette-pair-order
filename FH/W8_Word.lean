/-
FH.W8_Word. An even temporal word for the F.1 frame. A mixed
integer difference prescribes counts in columns of eight sites.
On any aligned rectangle the differences telescope to four corners.
-/
import FH.Fin_Tiles
import FH.F_Tiles
import FH.F_Cite2
noncomputable section
namespace FH.W8
open FH

/-- Number of double letters in the rectangle from the origin,
    rounded down. Signed areas allow arbitrary lattice placements. -/
def pairs (ν : ℝ) (x y : ℤ) : ℤ := ⌊ν * x * y / 2⌋

def col (ν : ℝ) (x y : ℤ) : ℤ := pairs ν (x+1) y - pairs ν x y

theorem col_err (ν : ℝ) (x y : ℤ) :
    |(col ν x y : ℝ) - ν * y / 2| ≤ 1 := by
  unfold col pairs
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (ν * ((x:ℝ)+1) * y / 2),
    Int.lt_floor_add_one (ν * ((x:ℝ)+1) * y / 2),
    Int.floor_le (ν * x * y / 2), Int.lt_floor_add_one (ν * x * y / 2)]

variable {ν : ℝ}

theorem increment (hν : |ν-1| ≤ 1/2) (x y : ℤ) :
    0 ≤ col ν x (y+8) - col ν x y ∧ col ν x (y+8) - col ν x y ≤ 8 := by
  have a := abs_le.mp (col_err ν x y)
  have b := abs_le.mp (col_err ν x (y+8))
  push_cast at b
  rw [abs_le] at hν
  constructor
  · exact_mod_cast (show 0 ≤ (col ν x (y+8):ℝ) - col ν x y by linarith)
  · exact_mod_cast (show (col ν x (y+8):ℝ) - col ν x y ≤ 8 by linarith)

def along (ν : ℝ) (o x y : ℤ) : ℤ :=
  let r := (y-o)%8
  min (col ν x (y-r) + r) (col ν x (y-r+8))

def word (ν : ℝ) (o : ℤ) (z : Site) : Letter :=
  if along ν o z.1 z.2 < along ν o z.1 (z.2+1) then .d else .e

theorem blank (ν : ℝ) (o : ℤ) (z : Site) : (word ν o z).blank = true := by
  unfold word; split <;> rfl

theorem even (ν : ℝ) (o : ℤ) (Z : Finset Site) : parity Z (word ν o) = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  unfold word; split <;> rfl

theorem along_aligned (hν : |ν-1| ≤ 1/2) (o x y : ℤ) (hy : 8 ∣ y-o) :
    along ν o x y = col ν x y := by
  unfold along
  rw [Int.emod_eq_zero_of_dvd hy]
  simpa using min_eq_left (sub_nonneg.mp (increment hν x y).1)

theorem jump (hν : |ν-1| ≤ 1/2) (o x y : ℤ) :
    (word ν o (x,y)).n = 2 * (along ν o x (y+1) - along ν o x y) := by
  have z : along ν o x y ≤ along ν o x (y+1) ∧ along ν o x (y+1) ≤ along ν o x y + 1 := by
    by_cases hy : 8 ∣ y+1-o
    · rw [along_aligned hν o x (y+1) hy]
      have t : (y-o)%8 = 7 := by omega
      unfold along
      simp only [t, show y-7+8 = y+1 by omega]
      have u := increment hν x (y-7)
      rw [show y-7+8 = y+1 by omega] at u
      omega
    · have t : (y+1-o)%8 = (y-o)%8+1 := by omega
      unfold along
      simp only [t, show y+1-((y-o)%8+1) = y-(y-o)%8 by omega]
      omega
  unfold word
  simp only
  split
  · change 2 = _; omega
  · change 0 = _; omega

theorem telesc (f : ℤ → ℤ) {a b : ℤ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k+1) - f k) = f b - f a := by
  have e : b = a + ((b-a).toNat : ℤ) := by omega
  conv => lhs; arg 1; arg 2; rw [e]
  conv => rhs; lhs; rw [e]
  generalize (b-a).toNat = n
  induction n with
  | zero => simp
  | succ n ih =>
    have p : Finset.Ico a (a+((n+1:ℕ):ℤ)) = insert (a+n) (Finset.Ico a (a+(n:ℤ))) := by
      ext i; simp only [Finset.mem_insert,Finset.mem_Ico];omega
    rw [p, Finset.sum_insert (by simp), ih]
    push_cast
    rw [← add_assoc]
    ring

#print axioms jump
end FH.W8
