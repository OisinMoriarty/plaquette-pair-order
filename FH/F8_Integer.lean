/-
Spatial lengths are integers. The real interval argument gives an exact
integer partition by restricting to half-open strips.
-/
import FH.F8_Axis
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

theorem axisZ {L u : ℕ} (x : ℤ) (p : (0:ℝ) < u) (h : (u:ℝ) ≤ L) :
    ∃ (I : Finset ℕ) (lo : ℕ → ℤ) (l : ℕ → ℕ), AxZ I lo l x L ∧ Good I (fun i => (l i:ℝ)) L u := by
  obtain ⟨n,H⟩ := seg_ex p h
  let I := Finset.range (n+1)
  let lo := fun i : ℕ => x + (i:ℤ) * u
  let l := fun i : ℕ => if i=n then L - n*u else u
  have b : n*u ≤ L := by
    have : (n:ℝ) * u ≤ L := by linarith [H.lo]
    exact_mod_cast this
  have ew : (fun i => (l i:ℝ)) = width L u n := by
    funext i
    dsimp only [l,width];split_ifs <;> simp [Nat.cast_sub b]
  have w (i : ℕ) : width L u n i = (l i:ℝ) := congrFun ew.symm i
  have ln (i : ℕ) : left x u i = (lo i:ℝ) := by simp [lo,left]
  refine ⟨I,lo,l,⟨?_,?_,?_,?_⟩, by rw [ew];exact H.good⟩
  · intro i hi
    have a := H.sub x hi
    rw [ln,w] at a;exact_mod_cast a
  · intro z h1 h2
    obtain ⟨i,hi,a,c⟩ := H.cov (show (x:ℝ) ≤ z by exact_mod_cast h1)
      (show (z:ℝ) < x + (L:ℝ) by exact_mod_cast h2)
    rw [ln] at a c;rw [w] at c
    exact ⟨i,hi,by exact_mod_cast a,by exact_mod_cast c⟩
  · intro i hi j hj z a b' c d
    refine H.dis (x:=x) hi hj (z:=z) ?_ ?_ ?_ ?_
    · rw [ln];exact_mod_cast a
    · rw [ln,w];exact_mod_cast b'
    · rw [ln];exact_mod_cast c
    · rw [ln,w];exact_mod_cast d
  · have a := Seg.sum (L:=L) (u:=u) (n:=n)
    rw [← ew] at a
    dsimp only at a;rw [← Nat.cast_sum] at a
    exact_mod_cast a

theorem axisR {L u : ℝ} (x : ℝ) (p : 1 ≤ u) (h : u ≤ L) :
    ∃ (J : Finset ℕ) (lo l : ℕ → ℝ) (S : Set ℝ), AxR J lo l x L S ∧ Good J l L u := by
  obtain ⟨n,H⟩ := seg_ex (by linarith : 0 < u) h
  obtain ⟨S,a⟩ := axisT H x p
  exact ⟨_,_,_,S,a,H.good⟩

end FH.F8
#print axioms FH.F8.axisZ
#print axioms FH.F8.axisR
