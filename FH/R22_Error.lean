import FH.R22_Restricted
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
theorem Guard.shell (v : Guard Q R δ a b) (h : panel Q j) (q : H22.Thick Q)
    (k : 3/2^j ≤ δ) (m : i ∈ struck Q R j) (u : bump δ a b (corner j i) ≠ 1) :
    i ∈ R22.edge Q R j δ := by
  obtain ⟨w,e⟩ := hit_iff.mp m
  obtain ⟨s,t,x,y⟩ := site_hit e
  have p := (on_grid q).mp y
  rw [loc_site] at p
  exact edge_mem.mpr ⟨m,v.edge u ((H22.close_grid h w x).trans k) p⟩

theorem Guard.diff (v : Guard Q R δ a b) (h : panel Q j) (q : H22.Thick Q)
    (k : 3/2^j ≤ δ) (e : Nested Q R) (H : Observer) (o) (fl) :
    |H.J o R fl - form H fl (boardN j) (blocks Q j) (probe δ a b o ∘ corner j)| ≤
      amount H o (R22.edge Q R j δ) (part Q R j) fl := by
  rw [v.read h q k,←(strike h e).add,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [amount,R22.edge,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i m
  by_cases t : bump δ a b (corner j i) = 1
  · rw [t,one_mul,sub_self,abs_zero]
    split <;> simp
  · rw [if_pos (edge_mem.mp (v.shell h q k m t)).2,←one_sub_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (bump_le ..))]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (bump_nn ..))

#print axioms Guard.diff
end FH.R22
