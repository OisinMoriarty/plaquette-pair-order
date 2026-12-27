/-
  Explicit face data for refinement. The affine interpolation calculation
  is that of FHE.PL.succ in HX_WB, now keeping the actual table.
-/
import FH.SH_VSmooth
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def realizes (n : ℕ) (U : V → V) (φ : Table) : Prop :=
  ∀ k : Cx n, ∀ x ∈ cell n k, U x = RT n φ x

theorem refine_rt {n U φ} (h : realizes n U φ) : realizes (n + 1) U (rf φ) := by
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have pw : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  have pw' : (2:ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  intro k x hx
  let k' : Cx n := fun i => ⟨(k i : ℕ) / 2, by have := (k i).2.trans_eq pw; omega⟩
  have hx' : x ∈ cell n k' := fun i => by
    obtain ⟨a, b⟩ := hx i
    have q : (k i : ℕ) = 2 * ((k i : ℕ) / 2) + (k i : ℕ) % 2 := (Nat.div_add_mod _ _).symm
    have q' : ((k i : ℕ) : ℝ) = 2 * (((k i : ℕ) / 2 : ℕ) : ℝ) + (((k i : ℕ) % 2 : ℕ) : ℝ) := by exact_mod_cast q
    have m1 : (((k i : ℕ) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
    have m0 : (0:ℝ) ≤ (((k i : ℕ) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [pw', div_lt_iff₀ (by positivity)] at a; rw [pw', lt_div_iff₀ (by positivity)] at b
    refine ⟨?_, ?_⟩
    · show (((k i : ℕ) / 2 : ℕ) : ℝ) / 2 ^ n < x i; rw [div_lt_iff₀ pn]; nlinarith
    · show x i < (((k i : ℕ) / 2 : ℕ) + 1 : ℝ) / 2 ^ n; rw [lt_div_iff₀ pn]; nlinarith
  rw [h k' x hx']
  funext i
  unfold RT
  rw [PW_in hx', PW_in hx]
  have uu : (fun j => up (fun j => (k j : ℕ)) i j / 2) = if (k i : ℕ) % 2 = 0 then (fun j => (k' j : ℕ)) else up (fun j => (k' j : ℕ)) i := by
    split_ifs with p
    · funext j; unfold up; rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; show ((k j : ℕ) + 1) / 2 = (k j : ℕ) / 2; omega
      · rw [Function.update_of_ne hj]
    · funext j; unfold up; rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]; show ((k j : ℕ) + 1) / 2 = (k j : ℕ) / 2 + 1; omega
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have ui : up (fun j => (k j : ℕ)) i i = (k i : ℕ) + 1 := Function.update_self ..
  have kk : (fun j => (k j : ℕ) / 2) = fun j => (k' j : ℕ) := rfl
  have q : (k i : ℕ) = 2 * (k' i : ℕ) + (k i : ℕ) % 2 := (Nat.div_add_mod _ _).symm
  rcases Nat.mod_two_eq_zero_or_one (k i : ℕ) with p | p
  · have q' : ((k i : ℕ) : ℝ) = 2 * ((k' i : ℕ) : ℝ) := by rw [p] at q; exact_mod_cast q
    have e1 : rf φ i (fun j => k j) = φ i fun j => k' j := by unfold rf; rw [if_pos p]
    have e2 : rf φ i (up (fun j => k j) i) = (φ i (fun j => k' j) + φ i (up (fun j => k' j) i)) / 2 := by
      unfold rf; rw [if_neg (by rw [ui]; omega), uu, if_pos p]
    rw [e1, e2, q', pw']; ring
  · have q' : ((k i : ℕ) : ℝ) = 2 * ((k' i : ℕ) : ℝ) + 1 := by rw [p] at q; exact_mod_cast q
    have e1 : rf φ i (fun j => k j) = (φ i (fun j => k' j) + φ i (up (fun j => k' j) i)) / 2 := by unfold rf; rw [if_neg (show ¬(k i : ℕ) % 2 = 0 by omega)]
    have e2 : rf φ i (up (fun j => k j) i) = φ i (up (fun j => k' j) i) := by
      unfold rf; rw [if_pos (by rw [ui]; omega), uu, if_neg (by omega)]
    rw [e1, e2, q', pw']; ring

theorem rf_diff (φ : Table) (k : Index) (i : Fin 3) :
    rf φ i (up k i) - rf φ i k =
      (φ i (up (fun j => k j / 2) i) - φ i (fun j => k j / 2)) / 2 := by
  have hu : (fun j => up k i j / 2) = if k i % 2 = 0 then (fun j => k j / 2)
      else up (fun j => k j / 2) i := by
    split_ifs with p <;> funext j
    · rcases eq_or_ne j i with rfl | hj
      · rw [up_self]; omega
      · rw [up_ne _ hj]
    · rcases eq_or_ne j i with rfl | hj
      · rw [up_self,up_self]; omega
      · rw [up_ne _ hj,up_ne _ hj]
  unfold rf
  rw [up_self, hu]
  by_cases p : k i % 2 = 0
  · rw [if_neg (by omega),if_pos p,if_pos p]; ring
  · rw [if_pos (by omega),if_neg p,if_neg p]; ring

theorem rf_bal {n : ℕ} {φ : Table} (h : balanced n φ) : balanced (n+1) (rf φ) := by
  intro k hk
  have hd : ∀ i, k i / 2 < 2^n := fun i => by
    have := hk i
    rw [pow_succ] at this
    omega
  simp_rw [rf_diff]
  rw [← Finset.sum_div,h _ hd,zero_div]

theorem rf_signed (n : ℕ) (φ : Table) (F : FHE.Face) (q : Fin 2 → ℕ) :
    signed (n+1) (rf φ) F q = signed n φ F (fun j => q j / 2) := by
  unfold signed rf
  rw [Fin.insertNth_apply_same,if_pos (by cases h : F.2 <;> simp [pow_succ])]
  congr 2
  funext i
  rcases F.1.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
  · simp only [Fin.insertNth_apply_same]
    cases h : F.2 <;> simp [pow_succ]
  · simp only [Fin.insertNth_apply_succAbove]

#print axioms refine_rt
#print axioms rf_bal
#print axioms rf_signed
end FH.QG.SH.VF
