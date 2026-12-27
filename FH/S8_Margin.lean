/-
FH.S8_Margin. A full layer at the last dyadic scale survives
rounding to the prescribed lattice at each spatial endpoint.
-/
import FH.S8_Empty
import FH.W8_Time
noncomputable section
namespace FH.S8
open FH

theorem margin (B : ℕ) (s : ℝ) (hB : 8192 ≤ (B:ℝ)) (hs : 4*W8.tol B ≤ s)
    (o a : ℤ) (N : ℕ) (u : Bool) (ha : (b₀:ℤ) ∣ a-o) (hw : b₀ ∣ N)
    (hd : |(N:ℝ)-s| ≤ b₀/2) :
    let j := lastLevel B s
    let p := xplane o u a (a+N) j
    Margin a N (p 1) (p (2^j-1)-p 1).toNat s (3*B) := by
  let j := lastLevel B s
  let p := xplane o u a (a+N) j
  have ht : 4 * (4*(B:ℝ)+4*256) ≤ s := by simpa [W8.tol,b₀] using hs
  have lev : (B:ℝ) ≤ s/2^j ∧ s/2^j < 2*(B:ℝ) :=
    FH.Fin.lastLevel_spec B s (by exact_mod_cast (by linarith : 0 < (B:ℝ))) (by linarith)
  have n : 0 < (2:ℕ)^j := by positivity
  have t : (2:ℕ)^j-1 < 2^j := by omega
  have ef : p 0 = a := (K.xp_ends j).1
  have el : p (2^j-1+1) = a+N := by rw [show (2:ℕ)^j-1+1 = 2^j by omega];exact (K.xp_ends j).2
  have w : ∀ k < 2^j, 16 ≤ ((p (k+1)-p k:ℤ):ℝ) ∧ ((p (k+1)-p k:ℤ):ℝ) ≤ 3*(B:ℝ) := by
    intro k hk
    have l := abs_lt.mp (FH.Fin.tile_width o u a N ha hw s _ hd j k hk)
    have q : (b₀:ℝ)/2/(2:ℝ)^j ≤ 128 := by
      rw [div_le_iff₀ (by positivity)]
      norm_num [b₀]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
    unfold p
    constructor <;> linarith
  have e1 := w 0 n
  have e2 := w _ t
  rw [ef] at e1
  rw [el] at e2
  norm_num [b₀,abs_le] at hd
  push_cast at e1 e2
  have l : (16:ℤ) ≤ p 1-a := by exact_mod_cast e1.1
  have r : (16:ℤ) ≤ a+N-p (2^j-1) := by exact_mod_cast e2.1
  have m : (2:ℤ) ≤ p (2^j-1)-p 1 := by
    exact_mod_cast (show 2 ≤ (p (2^j-1):ℝ)-(p 1:ℝ) by linarith)
  have r' : ((a+N-p (2^j-1)).toNat:ℝ) ≤ 3*(B:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)];push_cast;exact e2.2
  change Margin a N (p 1) (p (2^j-1)-p 1).toNat s (3*B)
  refine ⟨by omega,by omega,by omega,by linarith,?_,?_⟩
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)];push_cast;exact e1.2
  · rw [Int.toNat_of_nonneg (show 0 ≤ p (2^j-1)-p 1 by omega),add_sub_cancel]
    exact r'

#print axioms margin
end FH.S8
