import FH.J34_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J34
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

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)


lemma price (s : Frame P₀ c S Q a b lam C k cp U) (p : 0 < H)
    (rp : 0 < r) (ru : r ≤ Q.s) :
    er (1/S.P.h₀^2) * er (U * (a^2 + r^(S.P.σ-1))) +
      er (H * Q.s^(3*S.P.σ) * (a^2 + r^(S.P.σ-1))) ≤
    er (bound (coeff U H (tol S.P)) (Q.s^S.P.σ) a r) := by
  have hp := s.ok.d1.h0pos
  have up := s.up
  have mul := (coeffs s.up p (tolerance s).1).2.2
  rw [show 16*tol S.P = S.P.h₀ by unfold tol; ring] at mul
  have gain : r^(S.P.σ-1) ≤ Q.s^S.P.σ/r := by
    rw [Real.rpow_sub rp, Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow rp.le ru s.ok.exp.σpos.le) rp.le
  have pos := s.room.1
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),J33.power3 pos.le]
  apply ENNReal.ofReal_le_ofReal
  unfold bound
  rw [← mul_assoc, ← add_mul]
  refine mul_le_mul ?_ (add_le_add_left gain _) (by positivity)
    (mul_nonneg (J33.coeff_pos up p (tolerance s).1).le (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mul (by positivity))
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  exact add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (power s))) _

end FH.J34
#print axioms FH.J34.price
