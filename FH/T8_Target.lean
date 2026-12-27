/-
Steering a mobile word to prescribed letters on a small set. One blank is kept free elsewhere, so the word is mobile both before and after applying the group.
-/
import FH.T8_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open Letter
theorem fill (R : Finset Site) (N : ℤ) (π : ZMod 2) (hN : |N - R.card| + 1 ≤ (R.card : ℤ)) :
    ∃ w : Word, count R w = N ∧ parity R w = π := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < R.card by have := abs_nonneg (N - R.card); omega)
  have hcard : (R.erase z).card = R.card - 1 := Finset.card_erase_of_mem hz
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := R.erase z) (n := (N - R.card).natAbs)
    (by rw [Int.abs_eq_natAbs] at hN; omega)
  have hzA : z ∉ A := fun h => Finset.notMem_erase z R (hA h)
  have hAR : A ⊆ R := hA.trans (Finset.erase_subset _ _)
  let bl : Letter := if 0 ≤ N - R.card then .d else .e
  let w : Word := fun x => if x ∈ A then bl else if x = z ∧ π = 1 then .s else .c
  have hbl : bl.n - 1 = if 0 ≤ N - R.card then 1 else -1 := by simp only [bl]; split <;> rfl
  have hblp : bl.par = 0 := by simp only [bl]; split <;> rfl
  have hblb : bl.blank = true := by simp only [bl]; split <;> rfl
  refine ⟨w, ?_, ?_⟩
  · have e : ∀ x, (w x).n = 1 + if x ∈ A then bl.n - 1 else 0 := by
      intro x; simp only [w]; split_ifs <;> simp [n]
    unfold count
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hAR, hAc, hbl]
    split_ifs with h <;> omega
  · have e : ∀ x, (w x).par = if x = z then π else 0 := by
      intro x
      have hπ : π = 0 ∨ π = 1 := by revert π; decide
      by_cases hx : x = z
      · subst hx; rcases hπ with rfl | rfl <;> simp [w, hzA, par]
      · simp only [w, hx, false_and, if_false]; split_ifs <;> first | exact hblp | simp [par]
    unfold parity
    simp only [e, Finset.sum_ite_eq', hz, if_true]

theorem reserve (R : Finset Site) (N : ℤ) (π : ZMod 2) (hN : |N - R.card| + 3 ≤ (R.card : ℤ)) :
    ∃ w : Word, count R w = N ∧ parity R w = π ∧ ∃ y ∈ R, w y = .e := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < R.card by have := abs_nonneg (N - R.card); omega)
  have c := Finset.card_erase_of_mem hy
  obtain ⟨v,hv,hp⟩ := fill (R.erase y) N π (by rw [Int.abs_eq_natAbs] at hN ⊢; omega)
  refine ⟨Function.update v y .e,?_,?_,y,hy,Function.update_self _ _ _⟩
  · unfold count
    rw [←Finset.add_sum_erase R _ hy,Function.update_self,Letter.n,zero_add]
    exact (Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]).trans hv
  · unfold parity
    rw [←Finset.add_sum_erase R _ hy,Function.update_self,Letter.par,zero_add]
    exact (Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]).trans hp

theorem force (w u : Word) {T : Finset Site} (h : T ⊆ R) (hs : 8 * T.card ≤ R.card)
    (hm : 16 ≤ R.card) (hc : |(count R w : ℝ) - R.card| ≤ (R.card : ℝ) / 4) :
    ∃ v : Word, count R v = count R w ∧ parity R v = parity R w ∧
      (∀ x ∉ R, v x = w x) ∧ (∀ x ∈ T, v x = u x) ∧ ∃ y ∈ R, y ∉ T ∧ v y = .e := by
  have inv : 4 * |count R w - R.card| ≤ (R.card : ℤ) := by
    have : 4 * |(count R w : ℝ) - R.card| ≤ (R.card : ℝ) := by linarith
    exact_mod_cast this
  have lo : 0 ≤ count T u := Finset.sum_nonneg fun x _ => by cases u x <;> decide
  have hi : count T u ≤ 2 * T.card := (count_bd T u).2
  have t := Finset.card_sdiff_of_subset h
  obtain ⟨z,z1,z2,y,hy,y1⟩ := reserve (R \ T) (count R w - count T u) (parity R w - parity T u) (by
    rw [Int.abs_eq_natAbs] at inv ⊢; omega)
  let v := fun x => if x ∈ T then u x else if x ∈ R then z x else w x
  have vt : ∀ x ∈ T, v x = u x := fun x hx => by simp [v,hx]
  have vz : ∀ x ∈ R \ T, v x = z x := fun x hx => by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx; simp [v,a,b]
  refine ⟨v, ?_, ?_, fun x hx => by simp [v,hx,show x ∉ T from fun t => hx (h t)], vt,
    y,(Finset.mem_sdiff.mp hy).1,(Finset.mem_sdiff.mp hy).2,(vz y hy).trans y1⟩
  · have a : count (R \ T) v = count (R \ T) z := Finset.sum_congr rfl fun x hx => by rw [vz x hx]
    have b : count T v = count T u := Finset.sum_congr rfl fun x hx => by rw [vt x hx]
    have c : count (R \ T) v + count T v = count R v := Finset.sum_sdiff h
    omega
  · have a : parity (R \ T) v = parity (R \ T) z := Finset.sum_congr rfl fun x hx => by rw [vz x hx]
    have b : parity T v = parity T u := Finset.sum_congr rfl fun x hx => by rw [vt x hx]
    have c : parity (R \ T) v + parity T v = parity R v := Finset.sum_sdiff h
    rw [←c,a,b,z2,sub_add_cancel]

end FH.T8
