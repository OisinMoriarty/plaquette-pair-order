/-
FH.Gc7_Tail. A single exponential tilt controls the large-count tail of either measure.
-/
import FH.Gc7_Mass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def small (R : ℝ) (f : Density) : Density :=
  fun n ev ts => if (n:ℝ) ≤ R then f n ev ts else 0

def envelope (P : Params) (Q : Box) (b : Fin 3 → ℝ) : Density :=
  fun _ ev _ => major (boosted (boosted P)) 49 Q b ev

def allowance (P : Params) (Q : Box) :=
  Q.vol + limit (boosted (boosted P)) 49 Q

theorem boost (P : Params) (Q : Box) (b : Fin 3 → ℝ) (ev : Fin n → FreeEvent)
    (ts : Fin n → ℝ) :
    E n * major (boosted P) 49 Q b ev ≤ envelope P Q b n ev ts := by
  change E n * (E _ * rates _ _ _ _) ≤ E _ * rates (boosted (boosted P)) b Q ev
  rw [mul_left_comm, Tm7.boost (boosted P)]
  exact mul_le_mul_right' (E_le (Tm7.c_boost _ _)) _

theorem truncate (P : Params) (R : ℝ) (hb : n3 b ≤ 1) (d : Density)
    (h : ∀ n ev ts, d n ev ts ≤ E Q.vol * major (boosted P) 49 Q b ev) :
    mass Q d ≤ mass Q (small R d) + E (allowance P Q - R) := by
  have v : mass Q (envelope P Q b) ≤ E (limit (boosted (boosted P)) 49 Q) :=
    major_le hb Q _ _
  have s : mass Q d ≤ E 0 * mass Q (small R d) + E (Q.vol-R) * mass Q (envelope P Q b) := by
    apply Gc7.split (pres:=[])
    intro n ev
    by_cases hn : (n:ℝ) ≤ R
    · exact Or.inl fun ts _ _ => by simp [small,hn]
    refine Or.inr fun ts _ _ => (h n ev ts).trans ?_
    refine le_trans ?_ (mul_le_mul_left' (boost P Q b ev ts) _)
    rw [← mul_assoc,← BP.E_add]
    exact mul_le_mul_right' (E_le (by linarith)) _
  rw [BP.E_zero,one_mul] at s
  refine s.trans (add_le_add le_rfl ((mul_le_mul_left' v _).trans ?_))
  rw [← BP.E_add]
  exact E_le (le_of_eq (by unfold allowance;ring))
#print axioms truncate
end FH.Gc7
