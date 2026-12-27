/- The total absolute current of every box in a fixed disjoint family. -/
import FH.M22_Union
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}

def sign (S : Finset ι) (z : ℝ) (i : ι) := if i ∈ S then z else -z

def amount (H : Observer) (o : Fin 3) (I : Finset ι) (f : ι → Box) (fl : FreeList) :=
  ∑ i ∈ I, |H.J o (f i) fl|

theorem choice_sign (H : Observer) (o : Fin 3) (I : Finset ι) (f : ι → Box) (fl : FreeList)
    (z : ℝ) :
    ∃ S ∈ I.powerset, z*amount H o I f fl = ∑ i ∈ I, sign S z i * H.J o (f i) fl := by
  let S := I.filter (fun i => 0 ≤ H.J o (f i) fl)
  refine ⟨S,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  rw [amount,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rcases le_or_gt 0 (H.J o (f i) fl) with h|h
  · simp only [sign,S,Finset.mem_filter,hi,h,and_self,if_true,abs_of_nonneg h]
  · simp only [sign,S,Finset.mem_filter,not_le.mpr h,and_false,if_false,abs_of_neg h,mul_neg,neg_mul]

theorem card_fee (I : Finset ι) :
    (I.powerset.card:ℝ)*Real.exp (-(I.card:ℝ)-T) ≤ Real.exp (-T) := by
  rw [Finset.card_powerset]
  push_cast
  have p : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) p I.card)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1;ring

theorem signs (h : H.Tests μ o A C L W) (e : 0 < z) (u : z ≤ 1/2)
    (g : (I:Set ι).PairwiseDisjoint (fun i => region (f i)))
    (d : L + (∑ i ∈ I, (A*z^2*(f i).vol + C*wide (f i) W^2)) + I.card + T ≤ z*K) :
    Risk μ (fun fl => amount H o I f fl ≤ K) (Real.exp (-T)) := by
  let b (S : Finset ι) (fl : FreeList) := ∑ i ∈ I, sign S z i * H.J o (f i) fl
  have v (S : Finset ι) (_hS : S ∈ I.powerset) :
      Risk μ (fun fl => b S fl ≤ z*K) (Real.exp (-(I.card:ℝ)-T)) := by
    have a (i) : |sign S z i| = z := by unfold sign;split <;> simp [abs_of_pos e]
    have p := h ι I f (sign S z) g (fun i _ => (a i).le.trans u)
    have hm : RealFM (b S) := fun n ev =>
      Finset.measurable_sum I fun i _ => measurable_const.mul (H.intJ o (f i) n ev)
    refine (failure (B:=z*K) hm p).mono (fun _ _ => id) (Real.exp_le_exp.mpr ?_)
    have y (i) : sign S z i ^ 2 = z^2 := by rw [←sq_abs, a]
    simp only [y];linarith
  refine (union (I:=I.powerset) (P:=fun S fl => b S fl ≤ z*K) v).mono ?_ (card_fee I)
  intro fl _ p
  obtain ⟨S,hS,g⟩ := choice_sign H o I f fl z
  exact le_of_mul_le_mul_left (g.trans_le (p S hS)) e

#print axioms signs
end FH.M22
