/- Normalization constant for the actual finite experiment. -/
import FH.J12_Plot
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


def major (k cp : ℕ) : ℝ := 16 * (2 * 2^(k+1):ℝ)^3 * cp^2

lemma Room.major_pos (h : Room d k cp) : 0 < major k cp := by
  have p := h.2.1
  unfold major
  positivity

lemma Room.size (h : Room d k cp) :
    16*d^3 ≤ major k cp * Fintype.card (Draw d k cp) := by
  have p : 0 < (cp:ℝ) := by exact_mod_cast h.2.1
  have h1 : d ≤ (2*2^(k+1):ℝ)*cp*ns d k cp := by
    have x := h.counts.2
    rw [floorSize,div_div,div_le_iff₀ (by positivity)] at x
    linarith only [x]
  have h2 : d ≤ (2*2^(k+1):ℝ)*nt d k := by
    have x := h.counts.1
    rw [floorSize,div_div,div_le_iff₀ (by positivity)] at x
    linarith only [x]
  simp only [Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,major]
  have h3 := h.1
  calc 16*d^3 = 16*(d*d*d) := by ring
    _ ≤ 16*((2*2^(k+1):ℝ)*cp*ns d k cp * ((2*2^(k+1):ℝ)*cp*ns d k cp) *
        ((2*2^(k+1):ℝ)*nt d k)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul h1 h1 h3.le (by positivity)) h2 h3.le (by positivity)) (by norm_num)
    _ = _ := by ring

lemma Room.total (h : Room d k cp) (hu : 1 ≤ u) (hv : 1 ≤ v') (hw : 1 ≤ w) :
    er (2*u) * (er (2*v') * er (4*w)) ≤
      Fintype.card (Draw d k cp) * er (major k cp*u*v'*w / d^3) := by
  have hp := h.1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.size (by positivity : 0 ≤ u*v'*w)]

end FH.J12
#print axioms FH.J12.Room.total
