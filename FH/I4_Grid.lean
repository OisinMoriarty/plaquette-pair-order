/-
I4_Grid. The m² time bins against the unit cells, for J ∣ m and J ≤ m: every bin lies in ONE
cell, and the density time `pt` of a bin lies in a closed cell reached by `E.nearby` (itself or a
neighbour, cyclically). The wrap at 0 and J needs no separate case.
-/
import FH.V84K_Items
import FH.K9_EvLoc

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I4
open Classical FH.V84S

variable {J : ℕ} [NeZero J]

theorem jpos : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)

/-- the cell of a bin -/
def cel (J m : ℕ) [NeZero J] (k : Fin (m^2)) : Fin J :=
  ⟨k.val * J / m^2, by
    have hm : 0 < m^2 := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    rw [Nat.div_lt_iff_lt_mul hm, mul_comm J]
    exact Nat.mul_lt_mul_of_pos_right k.isLt jpos⟩

theorem cel_lft {m : ℕ} (k : Fin (m^2)) : ((cel J m k : ℕ) : ℝ) ≤ lft J (m^2) k ∧ lft J (m^2) k < (cel J m k : ℕ) + 1 := by
  have hm : 0 < m^2 := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hm' : (0:ℝ) < ((m^2 : ℕ) : ℝ) := by exact_mod_cast hm
  unfold lft
  constructor
  · rw [le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self (k.val * J) (m^2)
  · rw [div_lt_iff₀ hm']
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (k.val * J / m^2)) hm

theorem bin_cel {m : ℕ} (hd : J ∣ m) (k : Fin (m^2)) {x : ℝ} (hx : x ∈ bin J (m^2) k) :
    ((cel J m k : ℕ) : ℝ) < x ∧ x ≤ (cel J m k : ℕ) + 1 := by
  have hm : 0 < m^2 := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hm' : (0:ℝ) < ((m^2 : ℕ) : ℝ) := by exact_mod_cast hm
  have hJ : (0:ℝ) < J := by exact_mod_cast (jpos (J := J))
  obtain ⟨hx1, hx2⟩ := hx
  have hp : 0 < x * ((m^2 : ℕ):ℝ) / J := by have := hx1.1; positivity
  have hc : ⌈x * ((m^2 : ℕ):ℝ) / J⌉₊ = k.val + 1 := by
    unfold ix at hx2
    have := Nat.ceil_pos.2 hp
    omega
  have h2 : x * ((m^2 : ℕ):ℝ) / J ≤ k.val + 1 := by
    have := Nat.le_ceil (x * ((m^2 : ℕ):ℝ) / J); rw [hc] at this; exact_mod_cast this
  have h1 : (k.val : ℝ) < x * ((m^2 : ℕ):ℝ) / J := Nat.lt_ceil.1 (by omega)
  rw [lt_div_iff₀ hJ] at h1
  rw [div_le_iff₀ hJ] at h2
  constructor
  · refine (cel_lft k).1.trans_lt ?_
    unfold lft
    rwa [div_lt_iff₀ hm']
  · have gen (n M : ℕ) (hM : 0 < M) (hd : J ∣ M) : (n + 1) * J ≤ (n * J / M + 1) * M := by
      obtain ⟨w, rfl⟩ := hd
      have w0 : 0 < w := Nat.pos_of_mul_pos_left hM
      rw [mul_comm n J, Nat.mul_div_mul_left _ _ (jpos (J := J))]
      have : n + 1 ≤ (n / w + 1) * w := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) w0
      calc (n + 1) * J ≤ (n / w + 1) * w * J := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have key := gen k.val (m^2) hm (hd.trans (dvd_pow_self m two_ne_zero))
    have key' : ((k.val:ℝ) + 1) * J ≤ (((k.val * J / m^2 : ℕ):ℝ) + 1) * ((m^2 : ℕ):ℝ) := by exact_mod_cast key
    have : x * ((m^2 : ℕ):ℝ) ≤ ((cel J m k : ℕ) + 1) * ((m^2 : ℕ):ℝ) := h2.trans key'
    exact le_of_mul_le_mul_right this hm'

/-- wrapping a real number: the cell is the residue of the integer part -/
theorem wrap_cell (y : ℝ) : ∃ t : Fin J, ((t.val : ℕ) : ℤ) = ⌊y⌋ % J ∧ (t:ℝ) ≤ V84T.wrap J y ∧ V84T.wrap J y ≤ t + 1 := by
  have hJ : (0:ℝ) < J := by exact_mod_cast (jpos (J := J))
  have hJz : (0:ℤ) < J := by exact_mod_cast (jpos (J := J))
  have h0 := Int.emod_nonneg ⌊y⌋ hJz.ne'
  have h1 := Int.emod_lt_of_pos ⌊y⌋ hJz
  refine ⟨⟨(⌊y⌋ % J).toNat, by omega⟩, Int.toNat_of_nonneg h0, ?_⟩
  have e : V84T.wrap J y = ((⌊y⌋ % (J:ℤ) : ℤ) : ℝ) + Int.fract y := by
    unfold V84T.wrap
    have f : ⌊y / (J:ℝ)⌋ = ⌊y⌋ / (J:ℤ) := by
      have := Int.floor_div_natCast y J
      simpa using this
    have g := Int.emod_add_mul_ediv ⌊y⌋ (J:ℤ)
    have g' : (((⌊y⌋ % (J:ℤ) : ℤ)) : ℝ) = ⌊y⌋ - J * ((⌊y⌋ / (J:ℤ) : ℤ) : ℝ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast g
    rw [g', Int.fract, f, sub_mul, div_mul_cancel₀ _ hJ.ne', ← Int.self_sub_floor]; ring
  have c : (((⟨(⌊y⌋ % J).toNat, by omega⟩ : Fin J) : ℕ) : ℝ) = ((⌊y⌋ % (J:ℤ) : ℤ) : ℝ) := by
    have := Int.toNat_of_nonneg h0
    exact_mod_cast this
  rw [e]
  constructor
  · rw [c]; linarith [Int.fract_nonneg y]
  · rw [c]; linarith [Int.fract_lt_one y]

theorem near_of {k t : Fin J} {z : ℤ} (ht : ((t.val : ℕ) : ℤ) = z % J) (h : z = k.val - 1 ∨ z = k.val ∨ z = k.val + 1) :
    J86.E.Included (J86.E.nearby J) k t := by
  have hJ : 0 < J := jpos
  rw [J86.E.nearby_iff]
  have v (a : Fin J) : ((a.val : ℕ):ℤ) % J = a.val := Int.emod_eq_of_lt (by omega) (by have := a.isLt; omega)
  have o : (((1 : Fin J).val : ℕ) : ℤ) % J = 1 % J := by
    rw [Fin.val_one']; push_cast; exact Int.emod_emod_of_dvd _ dvd_rfl
  rcases h with rfl | rfl | rfl
  · right; right
    rw [eq_sub_iff_add_eq]
    refine Fin.ext ?_
    have : (((t + 1 : Fin J).val : ℕ) : ℤ) = k.val := by
      rw [Fin.val_add]; push_cast
      rw [Int.add_emod, o, ht, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.add_emod, sub_add_cancel, v]
    exact_mod_cast this
  · left
    refine Fin.ext ?_
    have := ht.trans (v k); exact_mod_cast this
  · right; left
    refine Fin.ext ?_
    have : ((t.val : ℕ) : ℤ) = ((k + 1 : Fin J).val : ℕ) := by
      rw [Fin.val_add]; push_cast
      rw [ht, Int.add_emod, ← o, ← Int.add_emod]
    exact_mod_cast this

/-- **The density time of a bin is in a neighbouring closed cell.** -/
theorem pt_cel {m : ℕ} (hJm : J ≤ m) (b : Bool) (k : Fin (m^2)) :
    ∃ t : Fin J, J86.E.Included (J86.E.nearby J) (cel J m k) t ∧ (t:ℝ) ≤ V84S.pt J m 1 b k ∧ V84S.pt J m 1 b k ≤ t + 1 := by
  have hJ : (0:ℝ) < J := by exact_mod_cast (jpos (J := J))
  have hm : (0:ℝ) < m := hJ.trans_le (by exact_mod_cast hJm)
  set y := lft J (m^2) k + sgn b * (J / (m*1)) with hy
  obtain ⟨t, ht, h1, h2⟩ := wrap_cell (J := J) y
  refine ⟨t, near_of ht ?_, h1, h2⟩
  obtain ⟨a1, a2⟩ := cel_lft (J := J) k
  have q0 : 0 < (J:ℝ) / (m*1) := by positivity
  have q1 : (J:ℝ) / (m*1) ≤ 1 := by rw [mul_one, div_le_one hm]; exact_mod_cast hJm
  have b1 : ((cel J m k : ℕ) : ℝ) - 1 ≤ y ∧ y < (cel J m k : ℕ) + 2 := by
    cases b <;> simp only [hy, sgn, if_true, Bool.false_eq_true, if_false] <;> constructor <;> linarith
  have f1 : ((cel J m k : ℕ) : ℤ) - 1 ≤ ⌊y⌋ := Int.le_floor.2 (by push_cast; exact b1.1)
  have f2 : ⌊y⌋ < ((cel J m k : ℕ) : ℤ) + 2 := Int.floor_lt.2 (by push_cast; exact b1.2)
  omega
end FH.I4
#print axioms FH.I4.bin_cel
#print axioms FH.I4.pt_cel
