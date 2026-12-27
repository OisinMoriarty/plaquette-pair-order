/-
Rounding a candidate side followed by recursive dyadic rounding loses strictly less than one lattice grain. The integer product absorbs the first rounding.
-/
import FH.AE_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

theorem refine_width {D : ℤ} {L : ℕ} (hD : (b₀:ℤ) ∣ D) (hL : b₀ ∣ L)
    (cl : |(L:ℝ)-u| ≤ 128) (fine : |(D:ℝ)-(L:ℝ)/2^j| < 256) :
    |(D:ℝ)-u/2^j| < 256 := by
  have p : 0 < (2:ℝ)^j := by positivity
  have f : |(D:ℝ)*2^j - L| < 256*2^j := by
    have g := mul_lt_mul_of_pos_right fine p
    have h : |(D:ℝ)-(L:ℝ)/2^j| * 2^j = |(D:ℝ)*2^j - L| := by
      calc _ = |((D:ℝ)-(L:ℝ)/2^j)*2^j| := by rw [abs_mul,abs_of_pos p]
        _ = _ := by rw [sub_mul,div_mul_cancel₀ _ p.ne']
    exact h ▸ g
  have fi : |D*2^j - (L:ℤ)| < (256:ℤ)*2^j := by exact_mod_cast f
  have d : (256:ℤ) ∣ D*2^j - L :=
    dvd_sub (dvd_mul_of_dvd_left hD _) (by exact_mod_cast hL)
  have refined : |D*2^j - (L:ℤ)| + 256 ≤ (256:ℤ)*2^j := by
    obtain ⟨x,hx⟩ := d
    rw [hx,abs_mul] at fi ⊢
    norm_num at fi ⊢
    omega
  have fr : |(D:ℝ)*2^j - L| + 256 ≤ (256:ℝ)*2^j := by exact_mod_cast refined
  apply lt_of_mul_lt_mul_right _ p.le
  calc |(D:ℝ)-u/2^j| * 2^j = |((D:ℝ)-u/2^j)*2^j| := by rw [abs_mul,abs_of_pos p]
    _ = |(D:ℝ)*2^j-u| := by rw [sub_mul,div_mul_cancel₀ _ p.ne']
    _ < _ := by linarith [abs_sub_le ((D:ℝ)*2^j) L u]


theorem width_bounds {D : ℤ} (hD : (b₀:ℤ) ∣ D)
    (cl : |(D:ℝ)-r| < 256) (hr : 256 ≤ r) :
    r/2 ≤ (D:ℝ) ∧ (D:ℝ) ≤ 2*r := by
  have ht : 0 < (D:ℝ) := by linarith [(abs_lt.1 cl).1]
  have hi : 0 < D := by exact_mod_cast ht
  have hl : (256:ℝ) ≤ D := by
    exact_mod_cast (show (256:ℤ) ≤ D from Int.le_of_dvd hi hD)
  constructor <;> linarith [(abs_lt.1 cl).1,(abs_lt.1 cl).2]

#print axioms refine_width
#print axioms width_bounds
end FH.QG.SH.MF.Tr.R12
