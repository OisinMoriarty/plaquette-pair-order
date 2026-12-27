/-
FH.BP_Slots. One finite list of times works for all phases, both conventions, and every side up to the parent side. The crude seventh power suffices for B.13.
-/
import FH.BP_Trials
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {D s : ℝ}

theorem ms_lower (s : ℝ) : s^3 ≤ (Ms s : ℝ) :=
  (Nat.le_ceil (s^3)).trans (Nat.cast_le.mpr (Nat.le_pow_clog (show 1 < 2 by decide) _))

theorem ms_upper (h : 2 ≤ D) : (Ms D:ℝ) ≤ 4*D^3 := by
  have d : 1 < D^3 := one_lt_pow₀ (by linarith) (by norm_num)
  have k : 1 < ⌈D^3⌉₊ := by exact_mod_cast d.trans_le (Nat.le_ceil (D^3))
  have e := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) k
  have p := Nat.clog_pos (show 1 < 2 by decide) k
  have m : Ms D ≤ ⌈D^3⌉₊ * 2 := by
    unfold Ms
    rw [← Nat.succ_pred_eq_of_pos p,pow_succ]
    exact Nat.mul_le_mul_right _ e.le
  have u : (Ms D:ℝ) ≤ ⌈D^3⌉₊ * (2:ℝ) := by exact_mod_cast m
  linarith only [u,d,Nat.ceil_lt_add_one (show 0 ≤ D^3 by linarith)]

theorem ms_mono (hs : 0 < s) (h : s ≤ D) : Ms s ≤ Ms D :=
  Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2
    (Nat.ceil_mono (pow_le_pow_left₀ hs.le h 3)))

def bases (Q : Box) := Finset.Icc (⌊Q.t0⌋-1) (⌈Q.t1⌉+1)
def ticks (Q : Box) := Finset.range (Ms Q.s+1)
def calendar (Q : Box) : Finset (ℤ × ℕ × ℕ × Bool) :=
  bases Q ×ˢ ticks Q ×ˢ ticks Q ×ˢ Finset.univ
def slot (z : ℤ × ℕ × ℕ × Bool) : ℝ :=
  z.1 + (if z.2.2.2 then -1 else 1) * (η * z.2.2.1 / (2 * ((z.2.1:ℝ)+1)))

def slots (Q : Box) := (calendar Q).toList.map slot

theorem bases_size (h : 1 ≤ Q.len) : ((bases Q).card:ℝ) ≤ 6*Q.len := by
  have p : ⌊Q.t0⌋ ≤ ⌈Q.t1⌉ := by
    have p' : (⌊Q.t0⌋:ℝ) ≤ (⌈Q.t1⌉:ℝ) :=
      (Int.floor_le _).trans ((show Q.t0 ≤ Q.t1 by unfold Box.t1;linarith).trans (Int.le_ceil _))
    exact_mod_cast p'
  unfold bases
  rw [Int.card_Icc]
  have eq : ((⌈Q.t1⌉+1+1-(⌊Q.t0⌋-1)).toNat:ℝ) = ((⌈Q.t1⌉+1+1-(⌊Q.t0⌋-1):ℤ):ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (show (0:ℤ) ≤ ⌈Q.t1⌉+1+1-(⌊Q.t0⌋-1) by omega))
  rw [eq]
  push_cast
  have t1 := Int.ceil_lt_add_one Q.t1
  unfold Box.t1 at t1 ⊢
  linarith only [h,t1,Int.lt_floor_add_one Q.t0]

theorem slots_size (hc : Q.IsCube) (h : 2 ≤ Q.s) : ((slots Q).length:ℝ) ≤ 300*Q.s^7 := by
  have hb := bases_size (Q:=Q) (by rw [hc.2.2.2];linarith)
  rw [hc.2.2.2] at hb
  have k : (Ms Q.s:ℝ)+1 ≤ 5*Q.s^3 := by
    linarith only [ms_upper h,one_lt_pow₀ (show 1 < Q.s by linarith) (show (3:ℕ) ≠ 0 by norm_num)]
  have p := mul_le_mul hb (mul_le_mul k (mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ 2 by norm_num))
    (by positivity) (by positivity)) (by positivity) (by positivity)
  simp only [slots,calendar,ticks,List.length_map,Finset.length_toList,Finset.card_product,Finset.card_range,
    Finset.card_univ,Fintype.card_bool]
  push_cast
  linarith only [p]

theorem slot_mem {j : ℤ} {i : ℕ} (hr : 0 < R.s) (h : R.s ≤ Q.s) (hi : i ≤ Ms R.s)
    (lo : Q.t0 < capTime R j i) (up : capTime R j i < Q.t1) : capTime R j i ∈ slots Q := by
  have k := abs_le.mp (W.capTime_near R j hi)
  unfold η at k
  have jb : j ∈ bases Q := by
    apply Finset.mem_Icc.2
    constructor
    · have v : (⌊Q.t0⌋:ℝ)-1 ≤ j := by linarith [Int.floor_le Q.t0]
      exact_mod_cast v
    · have v : (j:ℝ) ≤ ⌈Q.t1⌉+1 := by linarith [Int.le_ceil Q.t1]
      exact_mod_cast v
  have m := ms_mono hr h
  have f : (j,Ms R.s,i,R.ph.rev) ∈ calendar Q := by
    simp only [calendar,ticks,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true]
    exact ⟨jb,by omega,by omega⟩
  exact List.mem_map.mpr ⟨(j,Ms R.s,i,R.ph.rev),Finset.mem_toList.mpr f,rfl⟩

#print axioms slots_size
#print axioms slot_mem
end FH.BP
