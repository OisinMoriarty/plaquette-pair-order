/-
FH.Cn17_Charge. Estimate on the ambient shift cube, with the room condition imposed only where the candidate is actually used.
-/
import FH.BP_Placed
import FH.Cn17_FirstThree
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {u C k s e : ℝ} {Q : Box} {G : Graph} {fl : FreeList} {P : Params}

theorem charge (hu : 0 < u) (ph : Phase) (z : V3)
    (g : FH.GraphOk Q G) (cp : Cheap Q G C fl) :
    Bound u (4*C*Q.s^3*(24576/u)) (fun v => if Room Q (cand ph z u v) then burden Q (cand ph z u v) G fl else 0) := by
  have a := sum_bound (inside Q G)
    (price:=fun _ => 24576/u) (cost:=fun i v => bad (¬ Crossing (cand ph z u v) G i))
    (fun i _ => miss_edge hu ph z g i)
  have b := sum_bound Finset.univ
    (price:=fun i => tax Q fl i*(24576/u))
    (cost:=fun i v => tax Q fl i * bad (¬ hit (cand ph z u v) (fl.2.1 i) (fl.2.2 i)))
    (fun i _ => Bound.smul (miss_event hu ph z (fl.2.1 i) (fl.2.2 i)) (tax_nn ..))
  rw [Finset.sum_const,nsmul_eq_mul] at a
  rw [← Finset.sum_mul] at b
  have e := a.add b
  rw [← add_mul] at e
  refine (e.raise (mul_le_mul_of_nonneg_right (price_le cp) (by positivity))).mono ?_
  intro v hv
  split
  · rename_i room;rw [burden,count_eq room g,moves_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => bad_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (tax_nn ..) (bad_nonneg _))
theorem enough_at (he : 0 < e) (hu : 0 < u) (hc : 0 < C) (hd : 0 ≤ D) (hk : 0 < k)
    (h : D/k ≤ u) (b : 24576*4*C*k^3/e ≤ u^s) :
    4*C*D^3*(24576/u)/u^(2+s) ≤ e := by
  have t := pow_le_pow_left₀ hd ((div_le_iff₀ hk).mp h) 3
  rw [Real.rpow_add hu,Real.rpow_two]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*C*(u*k)^3*(24576/u) := by gcongr
    _ = e*(u^2*(24576*4*C*k^3/e)) := by field_simp
    _ ≤ _ := by gcongr

theorem few_at (he : 0 < e) (hu : 0 < u) (hc : 0 < C) (hd : 0 ≤ Q.s) (hk : 0 < k)
    (h : Q.s/k ≤ u) (b : 24576*4*C*k^3/e ≤ u^P.σ)
    (ph : Phase) (z : V3) 
    (g : FH.GraphOk Q G) (cp : Cheap Q G C fl) :
    Cover u (e) (fun v => Room Q (cand ph z u v) → burden Q (cand ph z u v) G fl ≤ u^(2+P.σ)) := by
  have a := charge hu ph z g cp
  refine ((a.markov (fun v _ => by split <;> first | exact burden_nonneg .. | exact le_rfl)
    (show 0 < u^(2+P.σ) by positivity)).raise (enough_at he hu hc hd hk h b)).weaken ?_
  intro v _ y rv
  simpa only [if_pos rv] using y


#print axioms few_at
end FH.E17
