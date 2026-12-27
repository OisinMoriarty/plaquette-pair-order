/-
All bounded mesh sizes use only the unconditional event-count exponential estimate.
-/
import FH.DT_Fuel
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

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

variable {K H ρ : ℝ}

theorem grid_size (m : ℕ) [NeZero m] : (Fintype.card (Grid m (binsT m)):ℝ) ≤ (m:ℝ)^3 := by
  simp only [Grid,XY,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  have l : (binsT m:ℝ) ≤ m := by exact_mod_cast (size_le (m:=m) le_rfl)
  refine (mul_le_mul_of_nonneg_left l (show 0 ≤ (m:ℝ)*m by positivity)).trans_eq ?_
  ring

theorem standing_v (a : |P.ν-1| ≤ 1/400) (m : ℕ) [NeZero m] (t : ℝ) (h : THist) :
    variation (standing P m (binsT m) t h) ≤ 4 * (m:ℝ)^3 := by
  have g (x : Letter) : |(x.n:ℝ) - P.ν| ≤ 4 := by
    have z : |(x.n:ℝ)| ≤ 2 := by cases x <;> norm_num [Letter.n]
    have p : |P.ν| ≤ 2 := by rw [abs_le] at a ⊢; constructor <;> linarith
    exact (abs_sub _ _).trans (by linarith)
  refine (Finset.sum_le_sum fun x _ => g (h.word m (time m (binsT m) t x.2.val) (origin x.1))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm]
  exact mul_le_mul_of_nonneg_left (grid_size m) (by norm_num)

theorem direct_v (a : |P.ν-1| ≤ 1/400) (m : ℕ) [NeZero m] (t : ℝ) (h : THist) (u b : Bool) :
    variation (direction P m (binsT m) t u b h) ≤ 2 * h.2.length + 4 * (m:ℝ)^3 := by
  cases u
  · exact le_add_of_nonneg_of_le (by positivity) (standing_v a m t h)
  · exact le_add_of_le_of_nonneg (vary_stream m (binsT m) t b h) (by positivity)

theorem tiny_cost (a : |P.ν-1| ≤ 1/400) (m : ℕ) [NeZero m] (t : ℝ) (h : THist)
    (q : Prism i) :
    cost P m (binsT m) t q h ≤ 256 * ((h.2.length:ℝ) + (m:ℝ)^3) := by
  let X := direction P m (binsT m) t q.1.1.1 q.1.2.1 h
  have u : variation (boxes P m (binsT m) t q h) ≤
      64 * ((2:ℝ)^i)^3 * (2*h.2.length + 4*(m:ℝ)^3) :=
    (Mesh.volume (edge_length q.1.1.2) (edge_length q.1.2.2) (edge_length q.2)
      (d m _ true) (d m _ false) (vert m _) X).trans
      (mul_le_mul_of_nonneg_left (direct_v a m t h _ _) (by positivity))
  rw [cost,Mesh.gauge,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (b:=variation (boxes P m (binsT m) t q h) / ((2:ℝ)^i)^3) ?_ ?_
  · rw [variation,Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (min_le_right _ _).trans_eq ?_
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^i)^3)]
  · rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ ((2:ℝ)^i)^3*h.2.length by positivity]

theorem tiny_ice (m : ℕ) [NeZero m] (t : ℝ) (i : ℕ) (h : THist) :
    ice m (binsT m) t i h ≤ 256 * ((h.2.length:ℝ) + (m:ℝ)^3) := by
  have u (z : Grid m (binsT m)) : chip m (binsT m) t i h z ≤ 1 := by
    unfold chip
    split <;> norm_num
  refine (Finset.sum_le_sum fun z _ => u z).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one]
  linarith [grid_size m,Nat.cast_nonneg (α:=ℝ) h.2.length,show 0 ≤ (m:ℝ)^3 by positivity]

def smallFee (H : ℝ) (N : ℕ) := (H+1)*2*(2:ℝ)^N

theorem Fuel.tiny (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m)
    (hH : 0 ≤ H) (a : Fuel P Φ m H) (h : i ≤ N) {Y : THist → ℝ}
    (p : ∀ x, Y x ≤ 256 * ((x.2.length:ℝ) + (m:ℝ)^3)) :
    Budget P Φ m i (smallFee H N) (fun x => 2*(Y x/512)) := by
  have e : Budget P Φ m i (smallFee H N) (fun x => (m:ℝ)^3+(x.2.length:ℝ)) := by
    refine translate_exp (X:=fun x => (x.2.length:ℝ)) a ?_
    have v := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
      (fee_pos hσ (m:=m) i).le
    have w : (m:ℝ)^3 ≤ 2*(2:ℝ)^N * fee P m i := by linarith [fee_volume hσ hi]
    have b := mul_le_mul_of_nonneg_left w (show 0 ≤ H+1 by positivity)
    unfold smallFee
    linarith
  exact e.mono fun x => by linarith [p x]
end Net
end FH.DT
#print axioms FH.DT.Net.tiny_cost
#print axioms FH.DT.Net.Fuel.tiny

