/-
Finite moving averages on an abelian group, commuting differences, subdivision and doubling.
-/
import FH.DT_Profile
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

namespace Mesh
open Classical
variable {M : Type} [AddCommGroup M] [Fintype M]
variable {f g : M → ℝ} {a b c : M} {n p q j N : ℕ} {r k l u v t : ℝ}


def band (a : M) (n : ℕ) (f : M → ℝ) := ∑ i ∈ Finset.range n, shift (i • a) f
def avg (a : M) (n : ℕ) (f : M → ℝ) := (n:ℝ)⁻¹ • band a n f
def delta (a : M) (f : M → ℝ) := f-shift a f
def mid (a : M) (f : M → ℝ) := (2⁻¹:ℝ) • (f + shift a f)

theorem sh0 (f : M → ℝ) : shift 0 f = f := by ext; simp [shift]
theorem sh_add (a b : M) (f : M → ℝ) : shift (a+b) f = shift a (shift b f) := by
  ext; simp [shift,add_assoc]
theorem sh_smul (a : M) (t : ℝ) (f : M → ℝ) : shift a (t • f) = t • shift a f := rfl

theorem band_sub (a : M) (n : ℕ) (f g : M → ℝ) :
    band a n (f-g) = band a n f - band a n g := by
  ext
  simp [band,shift,Finset.sum_sub_distrib]
theorem band_add (a : M) (n : ℕ) (f g : M → ℝ) :
    band a n (f+g) = band a n f + band a n g := by
  ext
  simp [band,shift,Finset.sum_add_distrib]
theorem band_neg (a : M) (n : ℕ) (f : M → ℝ) :
    band a n (-f) = - band a n f := by
  ext
  simp [band,shift]
theorem band_smul (a : M) (n : ℕ) (t : ℝ) (f : M → ℝ) :
    band a n (t • f) = t • band a n f := by
  ext
  simp [band,shift,Finset.mul_sum]
theorem band_shift (a : M) (n : ℕ) (b : M) (f : M → ℝ) :
    band a n (shift b f) = shift b (band a n f) := by
  ext
  simp [band,shift,add_right_comm]
theorem band_delta (a : M) (n : ℕ) (b : M) (f : M → ℝ) :
    band a n (delta b f) = delta b (band a n f) := by
  rw [delta,delta,band_sub,band_shift]
theorem band_comm (a : M) (n : ℕ) (b : M) (p : ℕ) (f : M → ℝ) :
    band a n (band b p f) = band b p (band a n f) := by
  ext
  simp only [band,Finset.sum_apply,shift]
  rw [Finset.sum_comm]
  simp only [add_right_comm]

theorem band_one (a : M) (f : M → ℝ) : band a 1 f = f := by simp [band,sh0]
theorem band_append (a : M) (n p : ℕ) (f : M → ℝ) :
    band a (n+p) f = band a n f + shift (n • a) (band a p f) := by
  unfold band
  rw [Finset.sum_range_add]
  congr 1
  ext
  simp [shift,add_smul,add_assoc]

theorem FTC (a : M) (n : ℕ) (f : M → ℝ) :
    band a n (delta a f) = delta (n • a) f := by
  induction n with
  | zero => simp [band,delta,sh0]
  | succ n ih =>
    rw [band_append,band_one,ih,add_smul,one_smul]
    unfold delta
    rw [sh_add]
    ext
    simp only [Pi.add_apply,Pi.sub_apply,shift]
    ring

theorem window (a : M) (n p : ℕ) (f : M → ℝ) :
    delta (n • a) (band a p f) = delta (p • a) (band a n f) := by
  rw [← band_delta,← FTC a n,band_comm,FTC,band_delta]

theorem avg_one (a : M) (f : M → ℝ) : avg a 1 f = f := by simp [avg,band_one]
theorem avg_twice (a : M) (n : ℕ) (f : M → ℝ) :
    avg a (n+n) f = mid (n • a) (avg a n f) := by
  rw [avg,avg,mid,band_append,sh_smul,← smul_add,smul_smul]
  congr 1
  push_cast
  rw [← two_mul,mul_inv]
theorem avg_comm (a : M) (n : ℕ) (b : M) (p : ℕ) (f : M → ℝ) :
    avg a n (avg b p f) = avg b p (avg a n f) := by
  simp only [avg,band_smul,smul_smul]
  rw [band_comm,mul_comm]
theorem avg_band (a : M) (n : ℕ) (b : M) (p : ℕ) (f : M → ℝ) :
    avg a n (band b p f) = band b p (avg a n f) := by rw [avg,avg,band_smul,band_comm]
theorem avg_delta (a : M) (n : ℕ) (b : M) (f : M → ℝ) :
    avg a n (delta b f) = delta b (avg a n f) := by
  rw [avg,avg,band_delta,delta,delta,smul_sub,sh_smul]
theorem avg_mid (a : M) (n : ℕ) (b : M) (f : M → ℝ) :
    avg a n (mid b f) = mid b (avg a n f) := by
  rw [avg,avg,mid,mid,band_smul,band_add,band_shift,sh_smul,← smul_add,smul_comm]

theorem Pay.mid (h : Pay f k u) (a : M) : Pay (Mesh.mid a f) k u := by
  have z := (h.add (h.sh a)).smul (show 0 ≤ (2⁻¹:ℝ) by norm_num)
  rwa [show (2⁻¹:ℝ)*(k+k) = k by ring,show (2⁻¹:ℝ)*(u+u) = u by ring] at z

theorem Pay.avg (h : Pay f k u) (a : M) (hn : 0 < n) : Pay (Mesh.avg a n f) k u := by
  have z := Pay.sum (S:=Finset.range n) (K:=fun _ => k) (U:=fun _ => u)
    (F:=fun i => shift (i • a) f) (fun i _ => h.sh _)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  have e := z.smul (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rwa [inv_mul_cancel_left₀ (show (n:ℝ) ≠ 0 by positivity),
    inv_mul_cancel_left₀ (show (n:ℝ) ≠ 0 by positivity)] at e

theorem Pay.delta (h : Pay f k u) (a : M) : Pay (Mesh.delta a f) (2*k) (2*u) := by
  rw [two_mul,two_mul]
  exact h.sub (h.sh _)
end Mesh
end FH.DT
#print axioms FH.DT.Mesh.FTC
#print axioms FH.DT.Mesh.Pay.avg

