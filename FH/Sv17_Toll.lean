/-
FH.Sv17_Toll. Expected number of caps plus actions originating in crowded cells per shifted box.
-/
import FH.Sv17_Scarce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

theorem toll (hu : 0 < u) (ph : Phase) (z : V3)
    (g : FH.GraphOk Q G) (rk : RankRule) (lam : Record) (fl : FreeList) (hd : Real.exp 1 ≤ D) :
    Bound u (((nFull Q G:ℝ) + Hot8.total D fl)*(24576/u)) (fun v => if Room Q (cand ph z u v) then ((scarce D rk ⟨Q,lam,G,fl,false⟩ (cand ph z u v)).acts.length : ℝ) else 0) := by
  have a := sum_bound (inside Q G)
    (price:=fun _ => 24576/u) (cost:=fun i v => bad (¬ Crossing (cand ph z u v) G i))
    (fun i _ => miss_edge hu ph z g i)
  have b := sum_bound Finset.univ
    (price:=fun i => extra D fl i*(24576/u))
    (cost:=fun i v => extra D fl i * bad (¬ hit (cand ph z u v) (fl.2.1 i) (fl.2.2 i)))
    (fun i _ => Bound.smul (miss_event hu ph z (fl.2.1 i) (fl.2.2 i)) (extra_nn ..))
  rw [Finset.sum_const,nsmul_eq_mul] at a
  rw [← Finset.sum_mul] at b
  have e := a.add b
  rw [← add_mul] at e
  refine (e.raise (mul_le_mul_of_nonneg_right (show ((inside Q G).card : ℝ) + ∑ i, extra D fl i ≤ (nFull Q G:ℝ) + Hot8.total D fl from add_le_add le_rfl (sum_extra hd fl)) (by positivity))).mono ?_
  intro v hv
  split
  · rename_i room
    rw [length_scarce]
    dsimp only
    rw [count_eq room g]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => bad_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (extra_nn ..) (bad_nonneg _))

#print axioms toll
end FH.Sv17
