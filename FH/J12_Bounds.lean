/- Spatial and temporal marginal counts. -/
import FH.J12_Band
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {x y z' u v' w : ℝ}
open FH.HX.Sh (ind_t ind_f ind_and)


lemma Room.horizontal (h : Room d k cp) (x : ℝ) (o : ℤ) (hu : 1 ≤ u) :
    (∑ i : Fin (ns d k cp), band x u (base cp o i:ℝ)) ≤ er (2*u) := by
  apply count x hu
  intro i j le
  have hcp : 1 ≤ (cp:ℝ) := by exact_mod_cast h.2.1
  have lt : (i.val:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast (show i.val ≤ j.val from le)
  unfold base
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hcp (sub_nonneg.2 lt)]

lemma time_sum (n : ℕ) (x : ℝ) (hu : 1 ≤ u) :
    (∑ i : Fin n, band (x-1) (u+1) (i.val:ℝ)) ≤ er (4*u) :=
  (count _ (by linarith : 1 ≤ u+1) _ (fun _ _ _ => le_rfl)).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

lemma time (x u : ℝ) (i : ℕ) (t : θ ∈ phases) :
    band x u (θ+i) ≤ band (x-1) (u+1) i := by
  unfold band
  by_cases h : x ≤ θ+i ∧ θ+i ≤ x+u
  · rw [ind_t h,ind_t ⟨by linarith [t.2],by linarith [t.1]⟩]
  · rw [ind_f h]; exact zero_le _

def hit (x y z u v w : ℝ) (V : Box) :=
  FH.HX.Sh.ind ((x ≤ (V.x1:ℝ) ∧ (V.x1:ℝ) ≤ x+u) ∧
    (y ≤ (V.x2:ℝ) ∧ (V.x2:ℝ) ≤ y+v) ∧ (z ≤ V.t0 ∧ V.t0 ≤ z+w))

lemma hit_le (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp)
    (x y z u v w : ℝ) (t : θ ∈ phases) :
    hit x y z u v w (plot Q k cp o i θ) ≤
      band x u (base cp o.1 i.1) * (band y v (base cp o.2 i.2.1) *
        band (z-1) (w+1) i.2.2.val) := by
  unfold hit
  rw [ind_and,ind_and (_ ≤ _ ∧ _ ≤ _) (_ ≤ _ ∧ _ ≤ _)]
  exact mul_le_mul_left' (mul_le_mul_left' (time _ _ _ t) _) _

end FH.J12
#print axioms FH.J12.hit_le
