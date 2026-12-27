/-
Explicit all-scale coarse bound on both placement observables by the number of events.
-/
import FH.DT_TileArea
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K
namespace Squares
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j : ℕ} {r t x : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}
  {A' C C' : ℝ}

theorem pl_mono {X Y : Test} (a : ∀ y, X y h ≤ Y y h) :
    place m o X h ≤ place m o Y h := by
  unfold place meanPl
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    lintegral_mono fun t => a _) _

theorem pl_plus (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) (c : ℝ≥0∞) (X : Test) (h : THist) :
    place m o (fun y h => c + X y h) h = c + place m o X h := by
  have e : place m o (fun _ _ => c) h = c := pl_const hd hm _
  nth_rw 2 [← e]
  unfold place meanPl
  simp only [lintegral_add_left measurable_const,Finset.sum_add_distrib,ENNReal.add_div]

theorem pl_mult (o : Site) (c : ℝ) (X : Test) (h : THist) :
    place m o (fun y h => er c * X y h) h = er c * place m o X h := by
  unfold place meanPl
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← Finset.mul_sum,
    div_eq_mul_inv,mul_assoc]

def pulses (m : ℕ) (y : Site × ℝ) (h : THist) :=
  er (6*sw m y.1 h.2 (fun _ => 1))

theorem pulse_bound (hd : b₀ ∣ m) (hm : 0 < m) (h : THist) :
    place m o (pulses m) h ≤ er ((b₀:ℝ)/m*6*h.2.length) := by
  have k := Rows.sw_est (v:=fun _ => 1) (X:=pulses m) (h:=h)
    hd hm o (fun _ => zero_le_one) (fun _ => le_rfl)
  have e (l : List TE) : (l.map (fun _ => (1:ℝ))).sum = l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [add_comm]
  rw [e,← ENNReal.ofReal_mul (by positivity)] at k
  exact k

theorem whole_frozen (hm : 0 < m) (y : Site × ℝ) (h : THist) (j : ℕ) :
    frozenL (rj m j) j (cutBox m hm y) (cutRec m y h) ≤ rj m j*24*(m:ℝ)^2 := by
  have r : 0 < rj m j := by unfold rj; positivity
  unfold frozenL
  rw [Finset.sum_filter]
  refine le_trans (b:=∑ _T ∈ tilesAt j, (rj m j)^3) (Finset.sum_le_sum fun T _ => by
    split_ifs <;> first | exact le_rfl | positivity) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_tilesAt j) (by positivity)).trans ?_
  unfold rj
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  field_simp
  norm_num

def crude (m : ℕ) (h : THist) := ((m:ℝ)^3 + h.2.length)/2

theorem both (hd : b₀ ∣ m) (hm : 0 < m) (a : |P.ν-1| ≤ 1/400) (j : ℕ)
    (c : 48 ≤ C) (b : 24*(b₀:ℝ) ≤ C) (h : THist) :
    place m o (cutX m hm (trL P (rj m j) j)) h ≤ er (C*(rj m j/m)*crude m h) ∧
    place m o (cutX m hm (frozenL (rj m j) j)) h ≤ er (C*(rj m j/m)*crude m h) := by
  have d0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have r : 0 < rj m j := by unfold rj; positivity
  have z : rj m j*24*(m:ℝ)^2 + 2*rj m j*((b₀:ℝ)/m*6*h.2.length) ≤
      C*(rj m j/m)*crude m h := by
    unfold crude
    field_simp
    linarith [mul_le_mul_of_nonneg_right c (show 0 ≤ (m:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_right b (show 0 ≤ (h.2.length:ℝ) by positivity)]
  constructor
  · refine (pl_mono (Y:=fun y h => er (rj m j*24*(m:ℝ)^2)+er (2*rj m j)*pulses m y h)
      (fun y => ?_)).trans ?_
    · dsimp only [pulses]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_le_ofReal ((whole_trace hd hm a r y h j).trans_eq
        (show _ = rj m j*24*(m:ℝ)^2 + 2*rj m j*(6*sw m y.1 h.2 (fun _ => 1)) by ring))).trans
        ENNReal.ofReal_add_le
    · rw [pl_plus hd hm o _ (fun y h => er (2*rj m j)*pulses m y h),pl_mult o _ (pulses m)]
      refine (add_le_add le_rfl (mul_le_mul_left' (pulse_bound hd hm h) _)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal z
  · refine (pl_mono (Y:=fun _ _ => er (rj m j*24*(m:ℝ)^2))
      (fun y => ENNReal.ofReal_le_ofReal (whole_frozen hm y h j))).trans ?_
    unfold place
    rw [pl_const hd hm]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_add_of_nonneg_right (by positivity)) z)
end Squares
end FH.DT
#print axioms FH.DT.Squares.both

