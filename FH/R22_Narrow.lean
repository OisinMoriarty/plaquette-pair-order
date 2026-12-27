import FH.R22_Strip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
theorem part_volume (h : panel Q j) (m : i ∈ struck Q R j) :
    (part Q R j i).vol ≤ 8*(Q.s/2^j)^3 := by
  have t : volume (region (part Q R j i)) ≤ volume (region (blocks Q j i)) :=
    measure_mono (by rw [clipped m]; exact Set.inter_subset_left)
  rw [region_vol,region_vol] at t
  have y : 0 ≤ (blocks Q j i).vol :=
    mul_nonneg (by positivity) (blocks Q j i).hlen.le
  exact ((ENNReal.ofReal_le_ofReal_iff y).mp t).trans (h.block_vol i)

theorem thin (h : panel Q j) (w : Q.s = c.D) (e : Nested Q R) (p : 0 < δ)
    (z : 1 ≤ δ*2^j) (v : t^2*(66*δ*8) ≤ 64) :
    M22.Group c t (edge Q R j δ) (part Q R j) := by
  refine ⟨fun _ hi _ hk => (strike h e).sep (edge_mem.mp hi).1 (edge_mem.mp hk).1,?_,?_⟩
  · intro i hi
    rw [←w]
    exact (hit_iff.mp (edge_mem.mp hi).1).2.small (h.large i)
  · have a := h.volume.1
    rw [←w]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun i hi => part_volume h (edge_mem.mp hi).1)) (sq_nonneg t)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (edge_card Q R p z) (by positivity))
      (sq_nonneg t)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right v (by positivity))
    exact le_of_eq (by field_simp)

#print axioms thin
end FH.R22
