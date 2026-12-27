/-
The L threshold here is fixed before the small parameter and slopes.
In particular it does not depend on J or on any retained sites.
-/
import FH.P84R_Fixed
import FH.C_Fin
import FH.GR_8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par topR Jd Rj)
open FHGR (ellOf)
variable {F : Fix3} {q : Par} {b L k : ℕ} {K : ℝ}

def side (b L : ℕ) := (ellOf b L:ℝ)
def radius (b L k : ℕ) := side b L/(2*k)

theorem ell_bounds (hb : 0 < b) (L : ℕ) :
    2*ellOf b L ≤ L ∧ L < 2*ellOf b L + 2*b := by
  have := Nat.mod_add_div (L/2) b
  have := Nat.mod_lt (L/2) hb
  unfold ellOf
  omega

theorem side_bounds (hb : 0 < b) (a : 4*b ≤ L) :
    (L:ℝ)/4 ≤ side b L ∧ side b L ≤ L/2 := by
  obtain ⟨u,v⟩ := ell_bounds hb L
  have w : (L:ℝ) ≤ 4*side b L := by unfold side; exact_mod_cast (by omega : L ≤ 4*ellOf b L)
  have y : 2*side b L ≤ (L:ℝ) := by unfold side;exact_mod_cast u
  constructor <;> linarith

theorem space (s : (L:ℝ)/4 ≤ side b L) (k₂ : 2 ≤ (k:ℝ))
    (large : 8*(k:ℝ)^3 ≤ Real.sqrt L) :
    (k:ℝ)^2*Real.sqrt L ≤ radius b L k := by
  refine (le_div_iff₀ (by linarith : (0:ℝ) < 2*k)).mpr ?_
  have y := mul_le_mul_of_nonneg_right large (Real.sqrt_nonneg (L:ℝ))
  rw [← pow_two,Real.sq_sqrt (Nat.cast_nonneg _)] at y
  linarith

theorem upper_radius (F : Fix3) (q : Par) (L : ℕ) :
    topR F q L ≤ Real.log (2+L)^F.M := by
  unfold topR
  split
  · exact Real.rpow_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) L;linarith)) _
  next h => exact FHGR.Rj_lt (by omega : Jd F q L - 1 < Jd F q L)

theorem tiny_price {r : ℝ} (lo : 1 ≤ r) (hi : r ≤ Real.sqrt L) :
    r^(3/2:ℝ) ≤ L := by
  refine (Real.rpow_le_rpow_of_exponent_le lo (by norm_num : (3/2:ℝ) ≤ 2)).trans ?_
  rw [Real.rpow_two]
  exact (Real.le_sqrt (by linarith) (Nat.cast_nonneg _)).mp hi

structure Room (F : Fix3) (q : Par) (b L : ℕ) : Prop where
  L2 : 2 ≤ L
  bpos : 0 < b
  width : 128*b ≤ L
  low : (L:ℝ)/4 ≤ side b L
  high : side b L ≤ (L:ℝ)/2
  deep : (F.X.P₀.K:ℝ)^2 * Real.sqrt L ≤ radius b L F.X.P₀.K
  room : max (3/2*q.Df) (max q.r₀ 1024) ≤ Real.sqrt L
  small : 2*Real.log (2+L)^F.M ≤ Real.sqrt L

theorem room_late (hF : F.Ok) (q : Par) (hb : 0 < b) :
    ∀ᶠ L : ℕ in atTop, Room F q b L := by
  let k := F.X.P₀.K
  have k₀ : 256 ≤ (k:ℝ) := by exact_mod_cast hF.x.kk.2.1
  let B := max (8*(k:ℝ)^3) (max (3/2*q.Df) (max q.r₀ 1024))
  have B0 : 0 ≤ B := le_max_of_le_left (by positivity)
  have log := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (C.log_small F.M (by norm_num : (0:ℝ) < 1/2))
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (B^2))
  filter_upwards [eventually_ge_atTop (128*b),log,big] with L w l h
  have r := side_bounds hb (by omega : 4*b ≤ L)
  have a : B ≤ Real.sqrt L := (Real.le_sqrt B0 (Nat.cast_nonneg _)).mpr h
  have z := max_le_iff.mp a
  refine ⟨by omega,hb,w,r.1,r.2,space r.1 (by change 2 ≤ (k:ℝ);linarith) z.1,z.2,?_⟩
  rw [Real.sqrt_eq_rpow]
  exact l

namespace Room
theorem small_top (a : Room F q b L) : topR F q L ≤ Real.sqrt L :=
  (upper_radius F q L).trans (by linarith [a.small,Real.sqrt_nonneg (L:ℝ)])

theorem log_le (a : Room F q b L) : 2*Real.log (2+L)^F.M ≤ (L:ℝ)/2 := by
  have r := (max_le_iff.mp (max_le_iff.mp a.room).2).2
  have e := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) L)
  exact a.small.trans (by nlinarith)

theorem update (a : Room F q b L) (ε : ℝ) : Room F { q with ε := ε } b L :=
  ⟨a.L2,a.bpos,a.width,a.low,a.high,a.deep,a.room,a.small⟩
end Room

#print axioms ell_bounds
#print axioms room_late
#print axioms Room.small_top
#print axioms Room.log_le
#print axioms tiny_price
end FH.P84R
