/-
FH.Short17_Card. Count all labels in a cube, allowing an overcount of the spatial blocks.
-/
import FH.Short17_Class
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize price Fits intensity bill_zero bill_nn)
variable {b : ℕ}
theorem sizes (hb : 0 < b) (hl : 1 ≤ Q.len) : ((labels b Q).card:ℝ) ≤ 3 * Q.vol * (b:ℝ)^2 := by
  let B := (b:ℝ)^2
  have hi : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hB : 1 ≤ B := one_le_pow₀ hi
  have hs : (Q.sites.card:ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  have v : (⌊Q.t1*B⌋+1-⌊Q.t0*B⌋).toNat ≤ (⌊Q.t1*B⌋+1-⌊Q.t0*B⌋ : ℤ) := by
    have : ⌊Q.t0*B⌋ ≤ ⌊Q.t1*B⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_right (by unfold Box.t1;linarith) (by linarith))
    omega
  have u : ((⌊Q.t1*B⌋ + 1 - ⌊Q.t0*B⌋).toNat:ℝ) ≤ 3*Q.len*B := by
    have a := Int.floor_le (Q.t1*B)
    have c := Int.lt_floor_add_one (Q.t0*B)
    have j := one_le_mul_of_one_le_of_one_le hl hB
    have d : ((⌊Q.t1*B⌋ + 1 - ⌊Q.t0*B⌋).toNat:ℝ) ≤ (⌊Q.t1*B⌋:ℝ)+1-⌊Q.t0*B⌋ := by exact_mod_cast v
    unfold Box.t1 at a d ⊢
    linarith
  unfold labels
  rw [Finset.card_product,Int.card_Icc,Nat.cast_mul]
  refine (mul_le_mul (Nat.cast_le.mpr Finset.card_image_le) u (by positivity) (by positivity)).trans ?_
  rw [hs]
  exact le_of_eq (by unfold Box.vol B;ring)

theorem generous (hb : 0 < b) (hQ : Q.IsCube) (hd : 256 ≤ Q.s) :
    ((labels b Q).card:ℝ) ≤ 24 * (Q.s*b)^3 := by
  have v := size_vol (BP.sized hQ hd)
  have a := sizes hb (Q:=Q) (by rw [hQ.2.2.2];linarith)
  refine a.trans ?_
  calc
    _ ≤ 3 * (8*Q.s^3) * (b:ℝ)^3 := by
        have t : 1 ≤ (b:ℝ) := by exact_mod_cast hb
        have j : 0 < Q.s := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num))
          (pow_le_pow_right₀ t (by decide)) (by positivity) (by positivity)
    _ = _ := by ring
#print axioms sizes
#print axioms generous
end FH.Short17
