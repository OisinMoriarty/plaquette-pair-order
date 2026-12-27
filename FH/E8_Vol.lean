/-
The exact torus weight is |X ∩ F| / |X|. Finiteness follows just from
the diameter restriction, with no regularity assumptions on the history.
-/
import FH.E8_One
import FH.R4_Refl4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E8
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17
open FH.R4 (kap kap_mem kap_le mem_tc)

def boxT (d J : ℕ) : Finset Cell :=
  let w := fun n : ℕ => Finset.Icc (-(2*n:ℤ)) (2*n)
  (w d ×ˢ w d) ×ˢ w J

theorem in_box {d J : ℕ} {X : Finset Cell} (h : kap d J (tcells d J) X ≠ 0) :
    X ∈ (boxT d J).powerset := by
  rw [Finset.mem_powerset]
  obtain ⟨h1,z,hz,hzX⟩ := kap_mem h
  have hz' := (mem_tc z).1 hz
  intro u hu
  have c : cdist u z ≤ cdiam X := le_trans (Finset.le_sup (f := fun z' => cdist u z') hzX)
    (Finset.le_sup (f := fun z => X.sup fun z' => cdist z z') hu)
  have c1 : cdist u z < d := by have := min_le_left d J; omega
  have c2 : cdist u z < J := by have := min_le_right d J; omega
  simp only [cdist,max_lt_iff] at c1 c2
  simp only [boxT,Finset.mem_product,Finset.mem_Icc]; omega

theorem phi_sum (d J : ℕ) (w : Word) (base : List Timed) (mk : FHG.Marks) (P : MPot) :
    PhiT P d J w base mk = ∑ X ∈ (boxT d J).powerset, kap d J (tcells d J) X *
      P X (liftH d J w base) (FHG.liftM d J mk) := by
  unfold PhiT
  simp only [kap,ite_mul,zero_mul]
  refine tsum_eq_sum fun X hx => ?_
  have eq : kap d J (tcells d J) X = 0 := by_contra fun e => hx (in_box e)
  simpa only [kap,ite_mul,zero_mul] using congrArg (fun t => t * P X (liftH d J w base) (FHG.liftM d J mk)) eq

theorem vol_est {d J : ℕ} (S : Finset (Finset Cell)) (f : Finset Cell → ℝ) {C : ℝ}
    (e : ∀ z : Cell, ∀ T : Finset (Finset Cell), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, |f X| ≤ C) :
    |∑ X ∈ S, kap d J (tcells d J) X * f X| ≤ C * tvol d J := by
  classical
  have ct : ((tcells d J).card : ℝ) = tvol d J := by simp [tcells,tbox,Box.sites,tvol,pow_two]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ X ∈ S, ∑ z ∈ tcells d J, if z ∈ X then |f X| else 0 := by
          refine Finset.sum_le_sum fun X _ => ?_
          by_cases hx : kap d J (tcells d J) X = 0
          · rw [hx,zero_mul,abs_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> simp
          obtain ⟨z,hz,hzX⟩ := (kap_mem hx).2
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) (kap_le _ _ _ _)).trans ?_
          have a := Finset.single_le_sum (f := fun z => if z ∈ X then |f X| else 0)
            (fun z _ => by dsimp only; split_ifs <;> simp) hz
          simpa only [if_pos hzX] using a
    _ ≤ ∑ _ ∈ tcells d J, C := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_filter]
          exact e z _ fun _ hx => (Finset.mem_filter.mp hx).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,ct,mul_comm]

theorem accum {N : ℕ} {ε B : ℝ} (hε : 0 < ε) (f : ℕ → Finset Cell → ℝ)  
    (T : Finset (Finset Cell)) (f0 : ∀ X, f 0 X = 0)
    (step : ∀ i < N, ∑ X ∈ T, |f (i+1) X - f i X| ≤ ε / 2 * (1/2)^i * B^2) :
    ∑ X ∈ T, |f N X| ≤ ε * B^2 := by
  have tel (X : Finset Cell) : f N X = ∑ i ∈ Finset.range N, (f (i+1) X - f i X) := by
    rw [Finset.sum_range_sub (fun i => f i X),f0,sub_zero]
  calc _ ≤ ∑ X ∈ T, ∑ i ∈ Finset.range N, |f (i+1) X - f i X| := by
          refine Finset.sum_le_sum fun X _ => ?_
          rw [tel]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, ε / 2 * (1/2)^i * B^2 := by
          rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i h => step i (Finset.mem_range.mp h)
    _ ≤ _ := by
          have g := Summable.sum_le_tsum (Finset.range N) (fun i _ => by positivity) (summable_geometric_two)
          rw [tsum_geometric_two] at g
          rw [← Finset.sum_mul,← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem lift_sec {d J : ℕ} {y h : FHG.Fld} {P : FHG.Fld → MPot} {ε : ℝ}
    (e : ∀ (ω : History) (mk : FHG.Marks) (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) →
      ∑ X ∈ T, |sec P y h X ω mk| ≤ ε * h.nm^2)
    (w : Word) (base : List Timed) (mk : FHG.Marks) :
    |PhiT (P (y.add h 1)) d J w base mk + PhiT (P (y.add h (-1))) d J w base mk -
      2 * PhiT (P y) d J w base mk| ≤ ε * h.nm^2 * tvol d J := by
  rw [phi_sum,phi_sum,phi_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (vol_est (d:=d) (J:=J) (boxT d J).powerset _
    (e (liftH d J w base) (FHG.liftM d J mk)))
  congr 1
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold sec; ring
end FH.E8
#print axioms FH.E8.accum
#print axioms FH.E8.lift_sec
