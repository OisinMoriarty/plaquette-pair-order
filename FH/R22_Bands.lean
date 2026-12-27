import FH.R22_Sites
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
def lane (j : ℕ) (d r : ℝ) :=
  (Finset.range (2^j)).filter (fun i : ℕ => |(i:ℝ)/2^j-d| ≤ r)

theorem in_lane {i : ℕ} :
    i ∈ lane j d r ↔ i < 2^j ∧ |(i:ℝ)/2^j-d| ≤ r := by
  simp [lane]

theorem lane_len (h : 0 < δ) (w : 1 ≤ δ*2^j) (x : ℝ) :
    ((lane j x (5*δ)).card:ℝ) ≤ 11*δ*2^j := by
  by_cases m : (lane j x (5*δ)).Nonempty
  · let lo := (lane j x (5*δ)).min' m
    let hi := (lane j x (5*δ)).max' m
    have l := Finset.min'_mem _ m
    have u := Finset.max'_mem _ m
    have b : lo ≤ hi := Finset.min'_le _ _ u
    have a : lane j x (5*δ) ⊆ Finset.Icc lo hi :=
      fun i z => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ z,Finset.le_max' _ _ z⟩
    have y : (hi:ℝ) / 2^j - lo / 2^j ≤ 10*δ := by
      change lo ∈ lane j x (5*δ) at l
      change hi ∈ lane j x (5*δ) at u
      linarith [abs_le.mp (in_lane.mp l).2,abs_le.mp (in_lane.mp u).2]
    rw [←sub_div,div_le_iff₀ (by positivity)] at y
    refine (Nat.cast_le.mpr (Finset.card_le_card a)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp m,Finset.card_empty,Nat.cast_zero]
    positivity

#print axioms lane_len
end FH.R22
