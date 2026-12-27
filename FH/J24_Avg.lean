/- A finite mean of translated costs, for the two discrete directions. -/
import FH.J24_Time
import FH.J23_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}


lemma avg (n : ℕ) (p : 0 < n) (z : ℝ) (f : ℕ → ℝ) :
    er |z - (∑ j ∈ Finset.range n, f j) / n| ≤
      er (n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, er |z - f j| := by
  have np : 0 < (n:ℝ) := by exact_mod_cast p
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have eq : z - (∑ i ∈ Finset.range n, f i) / n =
      (n:ℝ)⁻¹*(∑ i ∈ Finset.range n, (z - f i)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr np)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma finite_mean (q : Sample P₀ c S Q a b lam C) (Y : Box → Box) (F : ℕ → Patch)
    (n : ℕ) (hn : 0 < n)
    (eq : ∀ V ℓ, (∀ e ∈ ℓ, e.1 ≠ V.t0+E.t) →
      J11.score S.P (Y V) lam (unit E.dir) ℓ =
        ∑ j ∈ Finset.range n, face S.P V lam ℓ (F j))
    (f : ∀ j < n, Diff S b Q lam k cp o E (F j) X) :
    Near S b Q lam k cp o E Y n X := by
  obtain ⟨Φ,hs⟩ := q.rep
  have u := J23.add_cost (I:=Finset.range n)
    (f:=fun j i t => gap S.P E (F j) lam (plot Q k cp o i t)) (x:=fun _ => er X)
    hs (fun j hj => f j (Finset.mem_range.mp hj)) (fun _ _ _ _ _ => gap_meas _ _ _ _ _)
  refine (u.mul (er (n:ℝ)⁻¹) ENNReal.ofReal_ne_top).mono ?_ ?_
  · intro i t _
    let V := plot Q k cp o i t
    refine mono (Set.countable_singleton (V.t0 + E.t)) fun ℓ _ a => ?_
    dsimp only
    rw [eq V ℓ (fun y hy => a y hy)]
    exact avg n hn _ (fun j => face S.P V lam ℓ (F j))
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]

end FH.J24
#print axioms FH.J24.finite_mean
