/- A bounded number of ordinary actions during one tick cannot reach the center of a wider frozen neighborhood. -/
import FH.I17_Chain
import FH.R3_Pot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}

def nearCount (x : Site) (d : ℕ) (l : List Timed) :=
  (l.filter fun e => decide (touches x d e)).length

theorem locked.shrink (a : locked w₀ x n) (h : m ≤ n)
    (u : ∀ y, Near x y m → w₁ y = w₀ y) : locked w₁ x m := by
  intro y z hy hz
  rw [u y hy,u z hz]
  exact a y z (hy.mono h) (hz.mono h)

theorem still (v : runUnits e.us w₀ = some w₁) (s : ¬ touches x n e)
    (y : Site) (h : Near x y n) : w₁ y = w₀ y :=
  R3.runUnits_off _ _ _ (fun u hu k => s ⟨u,hu,k.symm ▸ h⟩) v

theorem tick (v : run l w₀ = some w₁)
    (mv : ∀ e ∈ l, touches x d e → Move e)
    (a : nearCount x d l ≤ n) (b : n ≤ d) (hk : locked w₀ x n) :
    ∀ e ∈ l, ¬ touches x 0 e := by
  induction l generalizing n w₀ with
  | nil => simp
  | cons e l ih =>
    rw [run,Option.bind_eq_some_iff] at v
    obtain ⟨z,hz,v⟩ := v
    have hmv := fun a ha => mv a (List.mem_cons_of_mem e ha)
    simp only [List.forall_mem_cons]
    by_cases y : touches x d e
    · simp [nearCount,y] at a
      obtain _|n := n
      · omega
      have s := lock_stop (mv e (List.mem_cons_self) y) hz hk
      exact ⟨fun h => s (h.mono (Nat.zero_le _)),ih v hmv (Nat.le_of_succ_le_succ a)
        (by omega) (hk.shrink (Nat.le_succ _) (still hz s))⟩
    simp [nearCount,y] at a
    have h : ¬ touches x n e := fun k => y (k.mono b)
    exact ⟨fun h => y (h.mono (Nat.zero_le _)),ih v hmv a b
      (hk.shrink le_rfl (still hz h))⟩

#print axioms tick
end FH.I17
