/-
Ordinary mark erasure. The additive error is charged to the distinct cells
of the inserted list, for both the open and the conditional convention.
-/
import FH.Marks_Through
open MeasureTheory
noncomputable section
namespace FH.RiskH.Prim
open FH.C FH.R6 FH.R6.CN Classical

def atMark (p : Site × ℝ) : Cell := (p.1,⌊p.2⌋)
def hit (mk : FHG.Marks) : Finset Cell := (mk.map atMark).toFinset

variable {s : Data} {k : ℕ}

theorem unchanged (ω : History) (m mk : FHG.Marks) (X : Finset Cell)
    (h : Disjoint (hit mk) X) :
    s.Φ k X ω (m ++ mk) = s.Φ k X ω m := by
  apply FH.R6.prefB_reads
  · exact fun _ _ => ⟨fun _ _ => rfl,rfl⟩
  rw [List.filter_append]
  suffices mk.filter (fun p => decide ((p.1,⌊p.2⌋) ∈ X)) = [] by rw [this,List.append_nil]
  refine List.filter_eq_nil_iff.mpr fun p hp => ?_
  have hh : atMark p ∈ hit mk := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hf := Finset.disjoint_left.mp h hh
  simpa [atMark] using hf

theorem diff_sum {a b : Finset Cell → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ T : Finset (Finset Cell), ∑ X ∈ T, |a X - b X| ≤ L) :
    |(∑' X, a X) - ∑' X, b X| ≤ L := by
  have h1 : Summable fun X => |a X - b X| :=
    summable_of_sum_le (fun X => abs_nonneg _) h
  have h2 : Summable (a-b) := h1.of_abs
  by_cases ha : Summable a
  · have hb : Summable b := by simpa only [Pi.sub_apply,sub_sub_cancel] using ha.sub h2
    rw [← ha.tsum_sub hb]
    have hh := norm_tsum_le_tsum_norm (f:=fun X => a X - b X)
      (by simpa [Real.norm_eq_abs] using h1)
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (h1.tsum_le_of_sum_le h)
  have hb : ¬ Summable b := fun he => ha (by simpa only [Pi.sub_apply,sub_add_cancel] using h2.add he)
  rw [tsum_eq_zero_of_not_summable ha,tsum_eq_zero_of_not_summable hb,sub_zero,abs_zero]
  exact hl

theorem diff_charge {E : Finset Cell} (p : Finset Cell → Prop) [DecidablePred p]
    (f g : Finset Cell → ℝ) (heq : ∀ X, Disjoint E X → f X = g X)
    (hf : ∀ z (U : Finset (Finset Cell)), (∀ X ∈ U, z ∈ X) → ∑ X ∈ U, |f X| ≤ 1 / 40)
    (hg : ∀ z (U : Finset (Finset Cell)), (∀ X ∈ U, z ∈ X) → ∑ X ∈ U, |g X| ≤ 1 / 40) :
    |(∑' X, if p X then f X else 0) - ∑' X, if p X then g X else 0| ≤ E.card / (20:ℝ) := by
  refine diff_sum (by positivity) fun T => ?_
  calc
    _ ≤ ∑ X ∈ T, ∑ z ∈ E, if z ∈ X then
          |f X| + |g X| else 0 := by
      refine Finset.sum_le_sum fun X _ => ?_
      have hp : 0 ≤ ∑ z ∈ E, if z ∈ X then
          |f X| + |g X| else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      by_cases h : p X
      swap
      · rw [if_neg h,if_neg h,sub_zero,abs_zero]
        exact hp
      rw [if_pos h,if_pos h]
      by_cases hd : Disjoint (E) X
      · conv_lhs => rw [heq X hd,sub_self,abs_zero]
        exact hp
      obtain ⟨z,hz,hX⟩ := Finset.not_disjoint_iff.mp hd
      have hu := Finset.single_le_sum (s:=E)
        (f:=fun z => if z ∈ X then |f X| + |g X| else 0)
        (fun z _ => by dsimp only; split_ifs <;> positivity) hz
      dsimp only at hu
      rw [if_pos hX] at hu
      exact (abs_sub _ _).trans hu
    _ ≤ ∑ _z ∈ E, (1/20:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_filter,Finset.sum_add_distrib]
      let U := T.filter fun X => z ∈ X
      have hX : ∀ X ∈ U, z ∈ X := fun X hX => (Finset.mem_filter.mp hX).2
      exact le_trans (add_le_add (hf z U hX)
        (hg z U hX)) (by norm_num)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem price_shift (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (p : Finset Cell → Prop) [DecidablePred p] (ω : History) (m mk : FHG.Marks) :
    |(∑' X, if p X then s.Φ k X ω (m++mk) else 0) -
      ∑' X, if p X then s.Φ k X ω m else 0| ≤ (hit mk).card / (20:ℝ) := by
  exact diff_charge p (fun X => s.Φ k X ω (m++mk)) (fun X => s.Φ k X ω m)
    (unchanged (s:=s) (k:=k) ω m mk) (hv.through prev (m++mk) ω) (hv.through prev m ω)

theorem shift (hv : s.Valid) (prev : ∀ j < k, s.Good j) (Q : Box) (e : FHG.ExtM)
    (mk : FHG.Marks) (ω : History) :
    |FHG.PhiOnM (s.Φ k) Q e mk ω - FHG.PhiOnM (s.Φ k) Q e [] ω| ≤
      (hit mk).card / (20:ℝ) := by
  cases e with
  | open_ => exact price_shift hv prev Q.inside ω [] mk
  | cond h m =>
    simpa only [FHG.PhiOnM,List.append_nil] using price_shift hv prev Q.meets (merge h ω) m mk

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.shift

