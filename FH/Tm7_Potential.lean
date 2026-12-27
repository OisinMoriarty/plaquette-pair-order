/-
FH.Tm7_Potential. The incidence estimate on the actual prefix suffices. Cubes shorter than one unit have no sites.
-/
import FH.Tm7_Sum
import FH.HX_UN
import FH.HX_WR
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
theorem cube_cells (h : Q.IsCube) : (BR.cellsOf Q).card ≤ 3 * Q.vol := by
  by_cases z : 1 ≤ Q.len
  · exact BR.cells_card z
  have u := (abs_le.mp h.2.2.1).2
  have e : Q.L1 < 256 := by
    have : (Q.L1:ℝ) < 256 := by
      norm_num [b₀] at u
      linarith [h.2.2.2]
    exact_mod_cast this
  have b : Q.L1 = 0 := Nat.eq_zero_of_dvd_of_lt h.1.2.2.1 e
  simp [BR.cellsOf,Box.sites,b,Box.vol]

variable {Φ : FHG.MPot} {ε : ℝ}

def norm (ε : ℝ) (Φ : FHG.MPot) :=
  ∃ β : Finset Cell → ℝ, (∀ X h m, |Φ X h m| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X:ℝ)) ^ 6 * β X ≤ ε

theorem potential [FHGR.U.Item3] (h : Q.IsCube) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (he : ∀ x m, Φ ∅ x m = 0) (a : norm ε Φ)
    (ext : FHG.ExtM) (x : History) : -(3*Q.vol) ≤ FHG.PhiOnM Φ Q ext [] x := by
  have v : 0 ≤ Q.vol := by unfold Box.vol;have := Q.hlen;positivity
  suffices d : |FHG.PhiOnM Φ Q ext [] x| ≤ ε * (3 * Q.vol) by
    exact (neg_le_neg (mul_le_of_le_one_left (by positivity) h1)).trans (abs_le.mp d).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cube_cells h) h0)
  obtain ⟨β,n1,n2⟩ := a
  cases ext with
  | open_ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X x []) (fun X => n1 X x []) n2 (BR.cellsOf Q)
      Q.inside fun X hX h0 => BR.inside_cell hX fun hh => h0 (by rw [hh]; exact he _ _)).2
  | cond h₀ m₀ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ x) (m₀ ++ [])) (fun X => n1 X _ _) n2
      (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).2

#print axioms potential
end FH.Tm7
