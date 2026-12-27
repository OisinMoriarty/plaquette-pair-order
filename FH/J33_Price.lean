/- A uniform bad-tile estimate covers small tiles, lateral strips,
   and time faces with the same coefficient. -/
import FH.J33_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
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


lemma cube (m : 1 ≤ M) : M^2 ≤ M^3 := pow_le_pow_right₀ m (by decide : 2 ≤ 3)

lemma small (a : ℝ) (p : 0 < η) (h : η ≤ 1) (m : 1 ≤ M)
    (c : 4/η ≤ C) (r₀ : 0 < r) (l : r ≤ nstrip η M) :
    1 ≤ bound C M a r := by
  have t := (strips p h m).2.2
  have mp := zero_lt_one.trans_le m
  have u := mul_le_mul c (cube m) (sq_nonneg _) ((by positivity : 0 < 4/η).le.trans c)
  have z : 1 ≤ r*(a^2 + M/r) := by
    rw [mul_add,mul_div_cancel₀ _ r₀.ne']
    linarith [mul_nonneg r₀.le (sq_nonneg a)]
  exact z.trans (mul_le_mul_of_nonneg_right (l.trans (t.trans u)) (by positivity))

lemma main (a : ℝ) (p : 0 < η) (h : η ≤ 1) (m : 1 ≤ M)
    (u : 0 < U) (c : 16*U/η^3 ≤ C) (r₀ : 0 < r)
    (l : (n:ℝ) ≤ 4/η*M^2) :
    1/(η*r^2) * (2*r * (2*U/η) * (r*a^2 + n*M)) ≤ bound C M a r := by
  let x := 4/η*M^2
  have mp := zero_lt_one.trans_le m
  have x₀ : 1 ≤ x := one_le_mul_of_one_le_of_one_le
    ((le_div_iff₀ p).mpr (by linarith)) (one_le_pow₀ m)
  have b : a^2 + n*(M/r) ≤ x*(a^2 + M/r) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) x₀)
      (mul_le_mul_of_nonneg_right l (by positivity))
  calc
    _ = 4*U/η^2 * (a^2 + n*(M/r)) := by field_simp; ring
    _ ≤ 4*U/η^2 * (x*(a^2 + M/r)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 16*U/η^3 * M^2 * (a^2 + M/r) := by unfold x; ring
    _ ≤ bound C M a r :=
      mul_le_mul_of_nonneg_right (mul_le_mul c (cube m) (sq_nonneg _)
        ((by positivity : 0 < 16*U/η^3).le.trans c)) (by positivity)

end FH.J33
#print axioms FH.J33.main
