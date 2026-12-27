/-
An exact six-copy description of multiplicities of a periodic interval, including offsets that wrap several times. The same calculation treats spatial coordinates and the shifted time mesh.
-/
import FH.DT_OctFee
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

def offsets (x w : ZMod M) (r : ℕ) :=
  (Finset.range r).filter fun (j : ℕ) => x + j = w
def hits (x w : ZMod M) (r : ℕ) : ℕ := (offsets x w r).card

def copies (x : ZMod M) (r : ℕ) (l : ℤ) :=
  (Finset.range 6).filter fun (k : ℕ) => (x.val:ℤ) ≤ l + M*k ∧ l + M*k < (x.val:ℤ)+r

theorem congr_axis (x : ZMod M) (l : ℤ) (d : ℕ) :
    x + d = (l:ZMod M) ↔ (M:ℤ) ∣ (x.val:ℤ) + d - l := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [ZMod.natCast_zmod_val,eq_comm]

theorem copy_eq (lo : -1 ≤ l) (hi : l < M) (hr : r ≤ 4*M) (x : ZMod M) :
    (copies x r l).card = hits x (l:ZMod M) r := by
  let φ := fun k : ℕ => (l + (M:ℤ)*k - x.val).toNat
  have a (k : ℕ) (h : k ∈ copies x r l) :
      (φ k:ℤ) = l + (M:ℤ)*k - x.val := Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 h).2.1)
  have pos : 0 < (M:ℤ) := by exact_mod_cast NeZero.pos M
  refine Finset.card_bij (fun k _ => φ k) ?_ ?_ ?_
  · intro k h
    change φ k ∈ offsets x (l:ZMod M) r
    have h' := (Finset.mem_filter.1 h).2
    have u := a k h
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (congr_axis _ _ _).2 ⟨k,?_⟩⟩
    omega
  · intro k h j b e
    change φ k = φ j at e
    have p := a k h
    have q := a j b
    rw [e] at p
    exact_mod_cast mul_left_cancel₀ pos.ne' (show (M:ℤ)*k = (M:ℤ)*j by omega)
  · intro j hj
    obtain ⟨hj,c⟩ := Finset.mem_filter.1 hj
    have u := Finset.mem_range.1 hj
    obtain ⟨k,eq⟩ := (congr_axis _ _ _).1 c
    have xv := x.val_lt
    have kl : 0 ≤ k := by
      by_contra! b
      have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) pos.le
      omega
    have ku : k < 6 := by
      by_contra! b
      have := mul_le_mul_of_nonneg_left b pos.le
      omega
    have t : l + (M:ℤ)*k.toNat = x.val + (j:ℤ) := by rw [Int.toNat_of_nonneg kl]; omega
    refine ⟨k.toNat,Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),by omega⟩,?_⟩
    change φ k.toNat = j
    unfold φ
    omega

theorem copy_bound (hr : r ≤ 4*M) (x w : ZMod M) : hits x w r ≤ 6 := by
  have z : ((w.val:ℤ):ZMod M) = w := by simp
  have p := copy_eq (by omega : -1 ≤ (w.val:ℤ)) (by exact_mod_cast w.val_lt) hr x
  rw [z] at p
  rw [← p]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem no_repeat (hr : r ≤ M) (x w : ZMod M) : hits x w r ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  intro a ha b hb
  obtain ⟨ua,ea⟩ := Finset.mem_filter.1 ha
  obtain ⟨ub,eb⟩ := Finset.mem_filter.1 hb
  have h : (a:ZMod M) = (b:ZMod M) := add_left_cancel (ea.trans eb.symm)
  have eq := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ((Finset.mem_range.1 ua).trans_le hr),
    ZMod.val_natCast_of_lt ((Finset.mem_range.1 ub).trans_le hr)] using eq

theorem unique_hit (hr : r ≤ 4*2^i) (same : ink i x = ink i y)
    (a : hits x w r ≠ 0) (b : hits y w r ≠ 0) : x = y := by
  obtain ⟨k,hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero a)
  obtain ⟨j,hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero b)
  obtain ⟨uk,ek⟩ := Finset.mem_filter.1 hk
  obtain ⟨uj,ej⟩ := Finset.mem_filter.1 hj
  have k1 := Finset.mem_range.1 uk
  have j1 := Finset.mem_range.1 uj
  have z : ((x.val:ℤ)+k : ℤ) ≡ ((y.val:ℤ)+j : ℤ) [ZMOD M] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).1 (by push_cast; simpa using ek.trans ej.symm)
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.1 z
  rcases ink_apart same with e|p
  · exact e
  have v : d = 0 := by
    have m0 : 0 < (M:ℤ) := by exact_mod_cast NeZero.pos M
    rcases lt_trichotomy d 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) m0.le
      unfold apart at p
      omega
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) m0.le
      unfold apart at p
      omega
  rw [v,mul_zero] at hd
  unfold apart at p
  omega

end Oct
end FH.DT
#print axioms FH.DT.Oct.copy_eq
#print axioms FH.DT.Oct.unique_hit

