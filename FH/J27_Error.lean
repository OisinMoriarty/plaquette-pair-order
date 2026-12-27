/- Separate the deterministic area error, concentration of the volume
   current, and comparison of the original face with the slab. -/
import FH.J27_Vol
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J27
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

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}


lemma vnorm (v : V3_D) (i : Fin 3) : |v i| ≤ n3 v := by
  fin_cases i
  · exact FH.abs_dot_le .x1hi v
  · exact FH.abs_dot_le .x2hi v
  · exact FH.abs_dot_le .thi v

def roundPrice (a d : ℝ) (v : V3_D) (n : ℕ) := a * (2000*d^2) * n3 v / n

lemma rounding (e : Setup Q k cp o E r n) (h : Rounded E r) (V : Box)
    (ha : 0 ≤ a) (v : V3_D) :
    |a * ((e.test V).vol - n*r^2) * v E.dir / n| ≤ roundPrice a Q.s v n := by
  unfold roundPrice
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_mul,abs_mul,abs_of_nonneg ha]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (volume_bound e h V) ha)
      (vnorm v E.dir) (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)

lemma decompose {Z f x H : ℝ} (hn : 0 < (n:ℝ))
    (h : |a * (Z - n*r^2) * d / n| ≤ H) :
    er |f - a*r^2*d| ≤ er H + (er (n:ℝ)⁻¹ * er |x-a*Z*d| + er |f-x/n|) := by
  have hp := (abs_nonneg _).trans h
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
    (by positivity) (abs_nonneg _),← ENNReal.ofReal_add hp (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show f - a*r^2*d = a*(Z-n*r^2)*d/n + ((n:ℝ)⁻¹*(x-a*Z*d)+(f-x/n)) by
    field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add h ((abs_add_le _ _).trans ?_))
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hn.le)]

lemma err_meas (P : Params) (B : Box) (lam : Record) (a : ℝ) (v x : V3_D) :
    Meas (J11.err P B lam a v x) := fun _ ev =>
  (((J11.score_meas P B lam x ev).sub_const (a*B.vol*dot3_D x v)).norm).ennreal_ofReal

end FH.J27
#print axioms FH.J27.decompose
#print axioms FH.J27.err_meas
