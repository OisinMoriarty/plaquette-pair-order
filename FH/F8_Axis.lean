/-
One-dimensional partitions used for the pressure estimate.
A short terminal piece is merged into its predecessor, including in time.
Every length is at least the chosen mesh. Only the last may be longer.
-/
import FH.F8_Cut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

def miss (L u : ℝ) : ℝ := if L = u then 0 else 1
theorem miss_nn (L u : ℝ) : 0 ≤ miss L u := by unfold miss; split <;> simp
theorem miss_le (L u : ℝ) : miss L u ≤ 1 := by unfold miss; split <;> simp

structure Good (I : Finset ℕ) (l : ℕ → ℝ) (L u : ℝ) : Prop where
  ne : I.Nonempty
  sz : ∀ i ∈ I, u ≤ l i ∧ l i < 2 * u
  cnt : (I.card:ℝ) * u ≤ L
  num : ∑ i ∈ I, miss (l i) u ≤ miss L (2 * u)

structure Seg (L u : ℝ) (n : ℕ) : Prop where
  pos : 0 < u
  lo : (n+1:ℝ) * u ≤ L
  hi : L < (n+2:ℝ) * u

def width (L u : ℝ) (n i : ℕ) := if i = n then L - n*u else u
def left (x u : ℝ) (i : ℕ) := x + i*u

theorem seg_ex {L u : ℝ} (p : 0 < u) (h : u ≤ L) : ∃ n, Seg L u n := by
  have m : 1 ≤ ⌊L/u⌋₊ := Nat.floor_pos.mpr ((one_le_div p).mpr h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊L/u⌋₊ ≠ 0)
  have a := Nat.floor_le (div_nonneg (p.le.trans h) p.le)
  have b := Nat.lt_floor_add_one (L/u)
  rw [hn] at a b; push_cast at a b
  exact ⟨n, p, (le_div_iff₀ p).mp a, by linarith [(div_lt_iff₀ p).mp b]⟩

variable {L u x : ℝ} {n : ℕ} (H : Seg L u n)
include H

theorem Seg.good : Good (Finset.range (n+1)) (width L u n) L u := by
  have p := H.pos
  refine ⟨⟨0,Finset.mem_range.mpr (by omega)⟩, ?_, ?_, ?_⟩
  · intro i _
    unfold width; split_ifs <;> constructor <;> linarith [H.lo,H.hi]
  · rw [Finset.card_range,Nat.cast_add,Nat.cast_one];exact H.lo
  · rw [Finset.sum_range_succ]
    have z : ∑ i ∈ Finset.range n, miss (width L u n i) u = 0 := by
      exact Finset.sum_eq_zero fun i hi => by simp [miss,width,(Finset.mem_range.mp hi).ne]
    rw [z,zero_add]
    by_cases e : L = 2*u
    · have a : (n:ℝ) ≤ 1 := by apply le_of_mul_le_mul_right _ p;linarith [H.lo]
      have b : 0 < (n:ℝ) := by apply pos_of_mul_pos_left _ p.le;linarith [H.hi]
      have na : n ≤ 1 := by exact_mod_cast a
      have nb : 0 < n := by exact_mod_cast b
      have : n = 1 := by omega
      subst n; simp [width,miss,e,two_mul]
    · exact (miss_le _ _).trans (by simp [miss,e])

omit H in
theorem Seg.sum : ∑ i ∈ Finset.range (n+1), width L u n i = L := by
  rw [Finset.sum_range_succ, Finset.sum_congr (s₂:=Finset.range n) rfl
    (show ∀ i ∈ Finset.range n, width L u n i = u from
      fun i hi => if_neg (Finset.mem_range.mp hi).ne)]
  simp [width]

theorem Seg.sub (x : ℝ) {i : ℕ} (hi : i ∈ Finset.range (n+1)) :
    x ≤ left x u i ∧ left x u i + width L u n i ≤ x + L := by
  have p := H.pos
  refine ⟨le_add_of_nonneg_right (by positivity : 0 ≤ (i:ℝ) * u),?_⟩
  unfold width left
  split_ifs with e
  · subst i; linarith
  · have t : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n from Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    linarith [H.lo,mul_le_mul_of_nonneg_right t p.le]

theorem Seg.cov {z : ℝ} (h1 : x ≤ z) (h2 : z < x+L) :
    ∃ i ∈ Finset.range (n+1), left x u i ≤ z ∧ z < left x u i + width L u n i := by
  have p := H.pos
  let j := ⌊(z-x)/u⌋₊
  have a : (j:ℝ)*u ≤ z-x := (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h1) p.le))
  have b : z-x < ((j:ℝ)+1)*u := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  by_cases e : j < n
  · refine ⟨j,Finset.mem_range.mpr (by omega),?_,?_⟩
    · unfold left;linarith
    · rw [width,if_neg e.ne];unfold left;linarith
  · have r : (n:ℝ) ≤ j := by exact_mod_cast (not_lt.mp e)
    refine ⟨n,Finset.mem_range.mpr (by omega),?_,?_⟩
    · unfold left;linarith [mul_le_mul_of_nonneg_right r p.le]
    · rw [width,if_pos rfl];unfold left;linarith

theorem Seg.end_le {i j : ℕ} (hj : j ∈ Finset.range (n+1)) (ij : i < j) :
    left x u i + width L u n i ≤ left x u j := by
  have p := H.pos
  have t := Finset.mem_range.mp hj
  have c : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from ij)
  rw [width,if_neg (by omega : i ≠ n)]
  unfold left; linarith [mul_le_mul_of_nonneg_right c p.le]

theorem Seg.dis {i j : ℕ} (hi : i ∈ Finset.range (n+1)) (hj : j ∈ Finset.range (n+1))
    {z : ℝ} (iz : left x u i ≤ z) (zi : z < left x u i + width L u n i)
    (jz : left x u j ≤ z) (zj : z < left x u j + width L u n j) : i = j := by
  rcases lt_trichotomy i j with l|e|r
  · exact absurd (zi.trans_le (H.end_le hj l)) (not_lt.mpr jz)
  · exact e
  · exact absurd (zj.trans_le (H.end_le hi r)) (not_lt.mpr iz)

theorem axisT (x : ℝ) (u1 : 1 ≤ u) :
    ∃ S, AxR (Finset.range (n+1)) (left x u) (width L u n) x L S := by
  let I := Finset.range (n+1)
  refine ⟨↑(I.image (left x u)), fun _ hi => H.sub x hi, ?_, ?_, Seg.sum, Finset.finite_toSet _,?_⟩
  · intro z h1 h2 hz
    obtain ⟨i,hi,l,r⟩ := H.cov h1.le h2
    exact ⟨i,hi,l.lt_of_ne (fun e => hz (Finset.mem_image.mpr ⟨i,hi,e⟩)),r⟩
  · exact fun _ hi _ hj _ a b c d => H.dis hi hj a.le b c.le d
  · exact fun i hi => u1.trans (H.good.sz i hi).1

end FH.F8
#print axioms FH.F8.axisT
#print axioms FH.F8.Seg.good
