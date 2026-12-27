/- A coordinate test in the concentration estimate. -/
import FH.J24_Observe
import FH.DT_Occ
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


def unit (o : Fin 3) : V3_D := fun i => if o = i then 1 else 0

lemma dot_unit (o : Fin 3) (v : V3_D) : dot3_D (unit o) v = v o := by
  simp [dot3_D,unit,ite_mul]

lemma spatial (ℓ : List Ev) : J11.spatial (unit 2) ℓ = 0 := by
  have h (y : Ev) : FH.BR.mvE (unit 2) y.2 = 0 := by
    rcases y with ⟨t,ev⟩
    cases ev with
    | pin => rfl
    | move _ u => cases u <;> simp [FH.BR.mvE,unit]
  simp [J11.spatial,h]

lemma axis_t (P : Params) (B : Box) (lam : Record) (ℓ : List Ev) (z : ℝ) :
    z - J11.score P B lam (unit 2) ℓ / B.len =
      ∫ y in phases, z - plane P B.sites lam (B.t0 + B.len*y) ℓ := by
  let f := fun t => (count B.sites (wordAt lam.wlo (parent lam ℓ) t) : ℝ)
  let g := fun t => z - (f t - P.ν * B.sites.card)
  change _ = ∫ y in Set.Ico (0:ℝ) 1, g (B.t0 + B.len*y)
  rw [integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul g B.hlen.ne',mul_zero,add_zero,mul_one]
  have hi : IntervalIntegrable f volume B.t0 (B.t0 + B.len) := DT.cnt_ii ..
  unfold g
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (by finiteness))
      (hi.sub (intervalIntegrable_const (by finiteness))),intervalIntegral.integral_const,
      intervalIntegral.integral_sub hi (intervalIntegrable_const (by finiteness)),intervalIntegral.integral_const,
      show (B.sites.card:ℝ) = B.L1 * B.L2 from by simp [Box.sites]]
  simp only [J11.score,spatial,unit,if_true,zero_add,one_mul,occupation,Box.t1,Box.vol,
    smul_eq_mul,f,parent]
  field_simp [B.hlen.ne']
  ring

lemma temporal (P : Params) (B : Box) (lam : Record) (ℓ : List Ev) (z : ℝ) :
    er |z - J11.score P B lam (unit 2) ℓ / B.len| ≤
      ∫⁻ y in phases, er |z - plane P B.sites lam (B.t0 + B.len*y) ℓ| := by
  rw [axis_t]
  simp only [← Real.enorm_eq_ofReal_abs]
  exact enorm_integral_le_lintegral_enorm _

end FH.J24
#print axioms FH.J24.temporal
